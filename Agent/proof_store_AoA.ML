(*  Title:  Agent/proof_store_AoA.ML
    Author: Qiyuan Xu (with AI assistance)

The AoA side of the proof store (§2.1): the three L1 RPCs (lookup / store /
invalidate, served by the Python module IsaMini.proof_store, one SQLite
wrapper — NOT the agent stack) and the level-0 lookup brick
`store_hit_replay`, which run_AoA (and, later, hammer_or_AoA) call before any
search.  Loaded by Minilang_AoA.thy BEFORE agent_server.ML.

L1 and L2 use the same key (the all-goals hash of the goal before any
preprocessing) and the same value shape (standard-machine times, proof text);
on the wire the times are (cpu_ms, wall_ms) nested in one slot.
Every RPC here degrades silently on failure — a downstream user may have no
Python at all, and an obligation must never die of that.  None of these RPCs
may touch the semantic DB; that holds by construction, the Python module does
not import the agent stack.
*)

signature PROOF_STORE_AoA = sig

  (* L1 query RPC: SOME (standard-machine times, proof text) on a hit; a MISS
     and ANY failure (no Python, no module, dead host) both return NONE. *)
  val l1_lookup : Phi_Proof_Store.proof_id -> (Phi_Proof_Store.times * string) option

  (* L1 write RPC, paired with the query.  Failures are swallowed silently. *)
  val l1_write : Phi_Proof_Store.proof_id * Phi_Proof_Store.times * string -> unit

  (* L1 invalidation RPC: deletes the row after a hit whose replay failed —
     the L1 mirror of the L2 tombstone.  Failures are swallowed silently. *)
  val l1_invalidate : Phi_Proof_Store.proof_id -> unit

  (* Level 0 (§2.3): the lookup-and-replay brick, every level before any
     search and outside any fork.  Three levels, in order; the first two are
     Phi_Proof_Store.lookup_cached_proof with `key` and `hash`,
     Maintain_And_Promote when write_store, else Maintain:
       1. L2 by proof id.  A hit that fails to replay is tombstoned and the
          lookup falls through.
       2. L2 by goal hash (skipped when no hash is given).  A hit that replays
          is promoted: written to L2 under `key` with that hash (gated by
          write_store; L2 only, never L1).  One that fails is forgotten in
          memory only (no frame) and the lookup falls through.
       3. L1 by proof id.  A hit that replays while L2 is cold is upgraded
          into an L2 entry (gated by write_store); one that fails is
          invalidated (l1_invalidate) and the result is a miss.
     Across all three: a record that already failed under an earlier level --
     same times, same text -- is not replayed again but counted as failed
     outright.  Invalidations are store maintenance and are NOT gated.
     Every level returns (standard-machine times, text) and replays through
     Phi_Sledgehammer_Solver.replay_record; a text of the form
     `aoa_replay "…"` enters the pure-ML §2.7 flow through that method, never
     through a second path.  The hash is computed by the caller: this brick
     holds no key recipe.  Do not wrap another timeout around this: the
     replay limits are replay_limits of the recorded std_time, applied inside
     the replay. *)
  val store_hit_replay : {key: Phi_Proof_Store.proof_id, hash: Hasher.digest option, write_store: bool}
                      -> Proof.context * thm
                      -> (Phi_Proof_Store.times * string * thm) option

end

structure Proof_Store_AoA : PROOF_STORE_AoA = struct

local open MessagePackBinIO.Pack MessagePackBinIO.Unpack in

fun l1_lookup key =
  \<^try>\<open>
    let val _ = Remote_Procedure_Calling.load [\<^unchecked_name>\<open>IsaMini.proof_store\<close>]
        val cmd : (string, ((int * int) * string) option) Remote_Procedure_Calling.command = {
              name = \<^unchecked_name>\<open>IsaMini.ProofStore.lookup\<close>,
              arg_schema = packString,
              ret_schema = unpackOption (unpackPair (unpackPair (unpackInt, unpackInt), unpackString)),
              callback = [],
              timeout = NONE }
     in Remote_Procedure_Calling.call_command cmd key
        |> Option.map (apfst Phi_Proof_Store.times_of_ms)
    end
  catch _ => NONE\<close>

fun l1_write (key, std_time, text) =
  \<^try>\<open>
    let val _ = Remote_Procedure_Calling.load [\<^unchecked_name>\<open>IsaMini.proof_store\<close>]
        val cmd : (string * (int * int) * string, unit) Remote_Procedure_Calling.command = {
              name = \<^unchecked_name>\<open>IsaMini.ProofStore.store\<close>,
              arg_schema = packTuple3 (packString, packPair (packInt, packInt), packString),
              ret_schema = unpackUnit,
              callback = [],
              timeout = NONE }
     in Remote_Procedure_Calling.call_command cmd
          (key, Phi_Proof_Store.ms_of_times std_time, text)
    end
  catch _ => ()\<close>

fun l1_invalidate key =
  ((*the L1 counterpart of L2's report_cache_is_outdated: the one countable signal
     for cross-family stale hits (UNIFIED_KEY_MINT_PLAN §5.7) -- keep the "L1" prefix,
     counting must separate the two ledgers*)
   warning ("L1 proof cache " ^ quote key ^ " is outdated!");
   \<^try>\<open>
    let val _ = Remote_Procedure_Calling.load [\<^unchecked_name>\<open>IsaMini.proof_store\<close>]
        val cmd : (string, unit) Remote_Procedure_Calling.command = {
              name = \<^unchecked_name>\<open>IsaMini.ProofStore.invalidate\<close>,
              arg_schema = packString,
              ret_schema = unpackUnit,
              callback = [],
              timeout = NONE }
     in Remote_Procedure_Calling.call_command cmd key
    end
  catch _ => ()\<close>)

end (*local*)

fun store_hit_replay {key, hash, write_store} (cs as (ctxt, _)) =
  let fun hit ((std_time, prf_text), (_, th)) = (std_time, prf_text, th)
      val access = if write_store then Phi_Proof_Store.Maintain_And_Promote
                   else Phi_Proof_Store.Maintain
   in case Phi_Proof_Store.lookup_cached_proof {id = key, hash = hash, access = access}
             Phi_Sledgehammer_Solver.replay_record cs of
        (SOME r, _) => SOME (hit r)
      | (NONE, failed) =>
          (* level 3.  L2 is cold under `key` here (a miss, or a hit tombstoned):
             an L1 hit is written as-is -- same times, same text. *)
          (case l1_lookup key of
             NONE => NONE
           | SOME s =>
               (case if member (op =) failed s then NONE else Phi_Sledgehammer_Solver.replay_record cs s of
                  SOME r =>
                    ((if write_store
                      then Phi_Proof_Store.update_cached_proof (Proof_Context.theory_of ctxt)
                             {id = key, hash = hash, rewrites = false} s
                      else ());
                     SOME (hit (s, r)))
                | NONE => (l1_invalidate key; NONE)))
  end

end
