(*TODO: name anounymous hyps ""*)

signature MINILANG_AGENT_AoA = sig

type driver = string
val default_driver: driver
(* True on the snapshot-test driver ("test" / "test.<case>") — deterministic
   scripted runs with no language model; the AoA gate exempts them and the
   REPL app's store bypass keys on the same predicate. *)
val is_test_driver: driver -> bool
val aoa_driver: string Config.T
val AoA_log_dir: string Config.T
val AoA_gen_thought: string Config.T
val AoA_gen_english: string Config.T
val AoA_interactive_retrieval: string Config.T
val AoA_retrieval_forking: string Config.T
val AoA_read_proof_store: bool Config.T
val AoA_write_proof_store: bool Config.T
val AoA_enable_write_memory: bool Config.T
val AoA_enable_read_memory: bool Config.T
val AoA_enable_locale: bool Config.T
val AoA_auto_use_concept: bool Config.T

(* The tactic whitelist of a context (docs/TACTIC_DESIGN.md): the entries the
   `AoA_tactics` declaration holds, in whitelist order (by agent-visible name).
   `name` is what the agent sees and writes (agent_method_name: the shortest
   name that resolves back to `full`), `full` the method name space's
   internal name, which the op stream carries. *)
type tactic_entry = {name: string, full: string, interpretation: string, in_prompt: bool,
                     key: Universal_Key.universal_key}
val tactics_of : Proof.context -> tactic_entry list
(* The ML entry of `AoA_tactics add:` (docs/TACTIC_DESIGN.md, section 5.1):
   entries by method name, each checked as the declaration checks it, a name
   declared before replaced, as the last declaration wins. *)
val add_tactics : (xstring * {interpretation: string, in_prompt: bool}) list ->
  Context.generic -> Context.generic

type state_id = string
type states = Minilang.state Symtab.table

type agent_cost = {input: int, cache_write: int, cache_read: int, output: int,
                   cost: real, tool_calls: int, isabelle_time: real, model_time: real,
                   quota_wait_time: real, request_counts: int * int * int * int}
val zero_cost: agent_cost

(* The nine-field cost line, shared by the AoA-side tracing print (which appends
   its locally-timed " time=" field) and the phi-side give-up print. *)
val string_of_cost : agent_cost -> string

(* Why an agent run gave up, as Python names it: "refute", "surrender",
   "resource_exhausted", "resource_unavailable" or "technical_failure". *)
type reason = string

(* Raised by raw_AoA to signal the agent gave up: the reason, the detail — the
   agent's own words for a refutation or a surrender, a diagnostic line for the
   others, possibly empty — and the cost. Exposed so the REPL-app wrapper in the
   Minilang_AoA_REPL session can catch it after the app moved out of this
   structure.
   Also raised BEFORE any agent starts (with reason "technical_failure" and
   zero_cost) when the goal cannot be brought into an AoA-workable shape —
   e.g. merge_segment (the third preprocessing segment) fails to atomize the
   shared-schematic subgoals. *)
exception Agent_Give_Up of reason * string * agent_cost

(* Failure-dispatch banners (PHI_VC_SOLVER D51): one line per give-up reason. *)
val banner_of : reason -> string

(* The message of a give-up, for whoever shows it: the banner over the detail,
   the banner alone when the detail is empty.  method_error, TAT's construct and
   phi's obligation solver (reasoners.ML) share it. *)
val give_up_message : reason -> string -> string

(* The one rendering, for a method, of what an agent run raises: a give-up by
   give_up_message; the engine's Internal_Failure by its own message, since
   it says the PROVER broke, not that the goal is hard, and nothing between a
   method and Isar renders it; anything else re-raised.  The `aoa` and
   `hammer_or_aoa` methods call it; TAT's construct for the engine's failure
   alone, a give-up being its product. *)
val method_error : exn -> 'a

(* The Minilang configuration shared by live agent runs and `aoa_replay` (D35).
   Thirteen unconditional Config.puts; the conditional
   `auto_interpret_for_embedding` put stays with the caller. *)
val configure_for_minilang : Proof.context -> Proof.context
val contextual_thms : Universal_Key.thm_uk_cache ->
  (string list * string list * string list * string list * string list) option ->
  Minilang.state -> (Universal_Key.universal_key * string) list
val check_looping_rules : (state_id -> Minilang.state) -> state_id * string list * bool * string list ->
  (int * string * (string * term) list) list

(* The task of a call: a registered name and its payload in wire form
   (docs/USER_OPERATIONS.md, section 5.1).  The two built-in tasks; a plugin's
   task is built by its caller the same way. *)
val usual : MiniLang_Agent_Plugin.task
val learning : string (*the original Isar proof*) -> MiniLang_Agent_Plugin.task

(* The AoA gate (D8/D16): AoA may start only under an interactive frontend, or
   with AOA_ALLOW_NONINTERACTIVE=yes.  Checked in raw_AoA's entry (first cell),
   so every caller hits it; replay never passes here (D29). *)
val aoa_allowed : unit -> bool

(* D34/D64: the two DETERMINISTIC preprocessing segments, shared verbatim by
   raw_AoA (recording) and the aoa_replay method (re-run on replay).  The
   nondeterministic split segment between them records a script instead
   (Goal_Preprocess.preprocess_split_recorded / the recorded text on replay). *)
val standard_tac_segment : Proof.context -> thm -> thm
val merge_segment : Proof.context -> thm -> thm

(* raw_AoA — the pure recording entry (§2.3): gate, the selection and the task
   resolved (an unregistered name is an error of the call) and their Python
   packages loaded (docs/USER_OPERATIONS.md section 5.2), three preprocessing
   segments, agent RPC.  NO store or cache logic inside.  Synchronous; the
   by-products are (xcmds, cost, replay time, proof text): the third component
   is what a REPLAY of this proof will spend (entry preprocessing + the final
   op stream's summed ML times, undivided by Timeout.scale); the fourth is the
   assembled `aoa_replay "<b64>"`, in the blob format known only to the blob
   codec (encode_blob and decode_blob, D41).  Futures exist one layer up:
   run_AoA obtains them from async_prove. *)
val raw_AoA : {driver: driver, minilang_cfg: MiniLang_Agent.cfg,
               budget: MiniLang_Agent.budget, invocation_id: string,
               task: MiniLang_Agent_Plugin.task,
               user_operations: MiniLang_Agent_Plugin.user_operation_selection}
           -> Proof.context * thm
           -> (MiniLang_Agent.xcmd list * agent_cost * Phi_Proof_Store.times * string) * thm

(* run_AoA — the caching wrapper around raw_AoA:
   [read_store -> level-0 three-level lookup, whose by-hash promotion and L1
   upgrade are themselves gated by write_store] -> raw_AoA -> [write_store ->
   write-back to L2 and L1].  bool option NONE follows the
   AoA_read_proof_store / AoA_write_proof_store configs.  On a level-0 hit the
   four by-products are ([], zero_cost, recorded times, stored text) in a
   fulfilled Future.value — the agent never ran. *)
val run_AoA : {driver: driver, minilang_cfg: MiniLang_Agent.cfg,
               budget: MiniLang_Agent.budget, invocation_id: string,
               read_store: bool option, write_store: bool option,
               async_mode: Phi_Sledgehammer_Solver.async_mode,
               task: MiniLang_Agent_Plugin.task,
               user_operations: MiniLang_Agent_Plugin.user_operation_selection}
           -> Proof.context * thm
           -> (MiniLang_Agent.xcmd list * agent_cost * Phi_Proof_Store.times * string) future * thm

(* hammer_or_AoA — the phi ↔ AoA facade (§2.3): level-0 three-level lookup
   (store_hit_replay, synchronous, outside any fork), then ONE fork wrapping
   strictly the MISS path: all_auto (engine multi-way search) ORELSE run_AoA —
   run_AoA alone under a test driver naming its case ("test.<case>"), whose
   case is the agent; the bare "test" keeps the engine.
   Both inner branches run read_store = write_store = SOME false — the one
   write-back (L2 + L1, both gated by THIS write_store) rides as a dependent
   task on the product future at the fork's end.  The returned proof text is
   for the store only; phi's oblg layer discards it (do not join it). *)
val hammer_or_AoA :
     {fact_override: Sledgehammer.fact_override,  (*fed to the engine branch only*)
      proof_id: Phi_Proof_Store.proof_id option,  (*NONE = derive the all-goals key*)
      hammer_timeout: Time.time option,           (*forwarded to all_auto*)
      async_mode: Phi_Sledgehammer_Solver.async_mode,
                                 (*THE one fork of the whole chain: every inner
                                   call is Sync.  Async carries phi's failure-text
                                   composer (§2.2) as its failure_msg*)
      read_store: bool option,   (*governs level 0's ALL THREE levels (L2 by id,
                                   L2 by goal hash, L1 by id); NONE follows
                                   AoA_read_proof_store*)
      write_store: bool option,  (*governs EVERY write: level 0's by-hash
                                   promotion and L1 upgrade, and the fork-end
                                   L2 + L1 writes; NONE follows
                                   AoA_write_proof_store.  NOT forwarded to the
                                   inner branches — they are constant SOME false*)
      task: MiniLang_Agent_Plugin.task,  (*what the agent is asked to do; usual for a proof*)
      user_operations: MiniLang_Agent_Plugin.user_operation_selection}
                                 (*(name, include?) pairs that add to or remove from
                                   the default user operations; see
                                   MiniLang_Agent_Plugin.active_operations*)
  -> Proof.context -> thm
  -> string future (*proof text; phi's oblg layer discards it*) * thm

(* hammer_or_AoA with the replay times beside the text, in the store's
   standard-machine form — a level-0 hit's record as stored, a miss's result as
   the write-back converts it — for a caller that keeps the proof (TAT's proof
   construction).  hammer_or_AoA is this with the times dropped. *)
val hammer_or_AoA' :
     {fact_override: Sledgehammer.fact_override, proof_id: Phi_Proof_Store.proof_id option,
      hammer_timeout: Time.time option, async_mode: Phi_Sledgehammer_Solver.async_mode,
      read_store: bool option, write_store: bool option,
      task: MiniLang_Agent_Plugin.task, user_operations: MiniLang_Agent_Plugin.user_operation_selection}
  -> Proof.context -> thm
  -> (Phi_Proof_Store.times * string) future * thm

(* Body of `by aoa` and `by hammer_or_aoa`, one method under two names
   (registered in Minilang_AoA.thy): hammer_or_AoA with async_mode = Sync,
   stores per config.  Renders every give-up reason through give_up_message;
   agent_cost goes to plain tracing (§6.2). *)
val hammer_or_aoa_method : thm list -> context_state -> context_state Seq.result Seq.seq

(* The blob of a stored proof -- base64 of msgpack (split script, op stream) --
   has exactly this encoder and this decoder (D41); the theory is the codec's,
   for the user operations' arguments. *)
val encode_blob : theory -> string * MiniLang_Agent.xcmd list -> string
val decode_blob : theory -> string -> string * MiniLang_Agent.xcmd list

(* Body of the `aoa_replay` method (registered in Minilang_AoA.thy, D39): pure
   ML replay of an assembled blob — no RPC, no Python.  Fails as a method
   failure (empty sequence). *)
val aoa_replay_method : string (*b64 blob*)
                     -> thm list -> context_state -> context_state Seq.result Seq.seq

(* Query entity by kind and name via the AoA query tool's Python core.
   Returns (formatted_text, is_error). *)
val query_by_name : Context.generic ->
  Universal_Key.entity_kind * string -> string * bool

(* The callback IsaMini.retrieve_entity and its theorem-role classifier, shared
   with PlainAgent. *)
val make_thm_roles : Proof.context -> thm list -> string list
val make_retrieve_entity_callback : (Proof.context -> thm list -> string list) ->
  Context_Callbacks.context_unpacker -> Remote_Procedure_Calling.callback'

end

structure MiniLang_Agent_AoA : MINILANG_AGENT_AoA = struct

type agent_cost = {
  input: int, cache_write: int, cache_read: int, output: int,
  cost: real, tool_calls: int, isabelle_time: real, model_time: real,
  quota_wait_time: real, request_counts: int * int * int * int
}

val zero_cost : agent_cost = {
  input = 0, cache_write = 0, cache_read = 0, output = 0,
  cost = 0.0, tool_calls = 0, isabelle_time = 0.0, model_time = 0.0,
  quota_wait_time = 0.0, request_counts = (0, 0, 0, 0)
}

(* One definition for every cost print: phi's give-up path prints exactly this
   line; the AoA-side tracing line appends its locally-timed " time=" field. *)
fun string_of_cost ({input, cache_write, cache_read, output, cost, tool_calls,
                     isabelle_time, model_time, quota_wait_time, ...} : agent_cost) =
  String.concat [
    "[AoA] input=", Int.toString input,
    " cache_write=", Int.toString cache_write,
    " cache_read=", Int.toString cache_read,
    " output=", Int.toString output,
    " cost=$", Real.fmt (StringCvt.FIX (SOME 4)) cost,
    " tool_calls=", Int.toString tool_calls,
    " isabelle_time=", Real.fmt (StringCvt.FIX (SOME 2)) isabelle_time, "s",
    " model_time=", Real.fmt (StringCvt.FIX (SOME 2)) model_time, "s",
    " quota_wait_time=", Real.fmt (StringCvt.FIX (SOME 2)) quota_wait_time, "s"]

type reason = string

exception Agent_Give_Up of reason * string * agent_cost

fun banner_of "refute" =
      "Refuted: the proof agent found this proof obligation does not hold:"
  | banner_of "resource_unavailable" =
      "The proof agent could not reach the language model backend. This is an infrastructure failure."
  | banner_of "resource_exhausted" =
      "The proof agent exhausted its budget before finding a proof. This usually means the goal is too hard for the agent to solve."
  | banner_of "surrender" =
      "The proof goal is hard and the proof agent was unable to solve it."
  | banner_of "technical_failure" =
      "The proof agent stopped for a technical reason:"
  | banner_of reason =
      "The proof agent gave up for an unrecognized reason (" ^ reason ^ "):"

fun give_up_message reason "" = banner_of reason
  | give_up_message reason detail = banner_of reason ^ "\n" ^ detail

fun method_error (Agent_Give_Up (reason, detail, _)) = error (give_up_message reason detail)
  | method_error (Phi_Sledgehammer_Solver.Auto_Fail (Phi_Sledgehammer_Solver.Internal_Failure msg)) =
      error msg
  | method_error exn = Exn.reraise exn

type driver = string
val default_driver = "ClaudeCode"

(* The snapshot-test driver ("test" / "test.<case>"): a deterministic scripted
   run, no language model behind it.  The AoA gate exempts it (author ruling
   2026-08-10) — the gate guards against unintended batch LM spend, which a
   test driver cannot incur; the REPL app's store bypass keys on the same
   predicate. *)
fun is_test_driver driver =
      String.isPrefix "test." driver orelse driver = "test"

(* A test driver naming its case ("test.<case>"): the case is the agent, so
   hammer_or_AoA' runs it without the engine first.  The bare "test" names no
   case and keeps the engine: phi declares it to prove by the engine alone and
   pay for no model, a miss then failing where the agent would start. *)
fun names_test_case driver = String.isPrefix "test." driver

(* Driver selection.  Unset in the context, the option falls back to the Isabelle
   settings variable AOA_DRIVER (etc/settings), then to default_driver.  Read
   lazily at each Config.get, so a `declare` still wins. *)
fun default_driver_of _ =
      (case getenv "AOA_DRIVER" of "" => default_driver | s => s)
val aoa_driver = Attrib.setup_config_string \<^binding>\<open>AoA_driver\<close> default_driver_of

type state_id = string
type states = Minilang.state Symtab.table
type cfg = MiniLang_Agent.cfg * MiniLang_Agent.budget

type context = {
    vars: (string * typ) list,
    hyps: (string * term) list
  }
type goal = {context: context, goal: term}
type goals = {context: context, goals: goal list}

fun chk_initial_state (states:states) =
  if Symtab.size states = 1
  then case Symtab.lookup states "$init"
    of SOME state => state
     | NONE => error "Not an initial state"
  else error "Not an initial state"

fun general_vars_of (Abs (name,typ,X)) rets = general_vars_of X (insert (op =) (name,typ) rets)
  | general_vars_of (A $ B) rets = general_vars_of B (general_vars_of A rets)
  | general_vars_of (Free (name,typ)) rets = insert (op =) (name,typ) rets
  | general_vars_of (Var ((name,0),typ)) rets = insert (op =) (name,typ) rets
  | general_vars_of (Var ((name,i),typ)) rets = insert (op =) (name^"."^string_of_int i,typ) rets
  | general_vars_of _ rets = rets

(*
fun goals_of_term (seen_vars:(string * typ) list) (hhf:term) : goal =
      let val (vs,hs,cl) = Minilang.strip_meta_and_hol_hhf hhf
       in {context = {vars = filter_out (member (op =) seen_vars) vs,
                      hyps = map (pair "" o single) hs},
           goal=cl}
      end
*)

fun global_context_of (ctxt, goal_sequent) : context =
  let val flattened_hyps = Facts.dest_static false
                            [(Proof_Context.facts_of (Local_Theory.target_of ctxt))]
                            (Proof_Context.facts_of ctxt)
                     |> filter (fn (\<^unchecked_name>\<open>local.this\<close>, _) => false | _ => true)
                     |> map (apsnd (map Thm.prop_of))
                     |> Minilang_Aux.flatten_facts
                     |> Minilang_Aux.filter_redundant_facts
      val vs = Term.add_frees (Thm.prop_of goal_sequent) []
   in {vars=vs, hyps=flattened_hyps}
  end

local open Find_Theorems in
fun map_criterion _ (Name s) = Name s
  | map_criterion _ Intro = Intro
  | map_criterion _ Elim = Elim
  | map_criterion _ Dest = Dest
  | map_criterion _ Solves = Solves
  | map_criterion F (Simp term) = Simp (F term)
  | map_criterion F (Pattern pat) = Pattern (F pat)
fun check_criterion ctxt =
  let val ctxt' = Proof_Context.set_mode Proof_Context.mode_pattern ctxt
   in map_criterion (MiniLang_Agent.read_term ctxt')
  end
fun uncheck_criterion ctxt = map_criterion (MiniLang_Agent.string_of_term ctxt)
end

local open MessagePackBinIO.Pack MessagePackBinIO.Unpack Remote_Procedure_Calling
in

fun context_packer ctxt =
  let val SOT  = MiniLang_Agent.string_of_term ctxt
      val SOTT = MiniLang_Agent.string_of_type ctxt
      val SOS  = MiniLang_Agent.string_of_sort ctxt
   in fn {vars, hyps}:context =>
      let val tfrees = fold (Term.add_tfreesT o snd) vars []
                       |> distinct (op =)
          val tvars_s = fold (Term.add_tvarsT o snd) vars []
                        |> distinct (op =)
          val tvar_list =
                map (fn (n, s) => (n, SOS s)) tfrees
              @ map (fn (ni, s) => (Term.string_of_vname ni, SOS s)) tvars_s
       in packTuple3
            (packPairList (packString, packString o SOTT),
             packPairList (packString, packString),
             packPairList (packString, packString o SOT))
            (vars, tvar_list, hyps)
      end
   end

fun goal_packer ctxt =
  let val SOT  = MiniLang_Agent.string_of_term ctxt
      val context_packer = context_packer ctxt
   in fn {context,goal}:goal =>
        packPair (context_packer, packString o SOT) (context,goal)
  end

local open Find_Theorems in
fun pack_criterion (Name s) = packPair (packInt, packString) (0, s)
  | pack_criterion Intro  = packPair (packInt, packUnit) (1, ())
  | pack_criterion Elim   = packPair (packInt, packUnit) (2, ())
  | pack_criterion Dest   = packPair (packInt, packUnit) (3, ())
  | pack_criterion Solves = packPair (packInt, packUnit) (4, ())
  | pack_criterion (Simp term)   = packPair (packInt, packString) (5, term)
  | pack_criterion (Pattern pat) = packPair (packInt, packString) (6, pat)
val unpack_criterion =
  unpackPair_dep' unpackInt (
    fn 0 => unpackString #> apfst Name
     | 1 => unpackUnit   #> apfst (K Intro)
     | 2 => unpackUnit   #> apfst (K Elim)
     | 3 => unpackUnit   #> apfst (K Dest)
     | 4 => unpackUnit   #> apfst (K Solves)
     | 5 => unpackString #> apfst Simp
     | 6 => unpackString #> apfst Pattern
     | _ => raise Unpack
  )
end

fun minilang_items_packer ctxt =
      context_packer ctxt o (fn (items:Minilang.items) =>
        let val (vars, local_facts) = items
            (* local_facts is already flattened as (string * term) list *)
         in {vars = vars, hyps = local_facts}
        end)
(* The flat goal of a state: its leading goal with the goal's items and goal
   hints (docs/GOAL_HINTS.md, section 4), and the goals count. The hints are
   computed here, with the state's own context, so every state Python holds
   carries the hints of its own leading goal. *)
type flat_goal = (Minilang.items * term * Agent_Hint.goal_hint list) option * int

fun flat_goal_of s : flat_goal =
  (case Minilang.leading_goal_data s of
     (SOME (items, goal), count) =>
       (SOME (items, goal, Agent_Hint.goal_hints (Minilang.context_of s) goal), count)
   | (NONE, count) => (NONE, count))

(* The wire: 0 when solved, else (1, (items, goal_text, [(serial, text)]), count). *)
fun minilang_flat_goal_packer ctxt =
  let val item_packer = minilang_items_packer ctxt
      val term_packer = packString o MiniLang_Agent.string_of_term ctxt
      val hint_packer =
        packList (packPair (packInt, packString)) o map (fn {serial, text} => (serial, text))
   in fn (SOME (items, leading_goal, hints), count) =>
        packTuple3 (packInt, packTuple3 (item_packer, term_packer, hint_packer), packInt)
                    (1, (items, leading_goal, hints), count)
       | (NONE, _) =>
        packInt 0
  end

exception USED_LEMMAS of string list

fun minilang_message_packer ctxt (running_op : MiniLang_Agent_Plugin.registration option) =
  let val minilang_items_packer = minilang_items_packer ctxt
      val string_of_type = MiniLang_Agent.string_of_type ctxt
      (* The tagged form of each message Python reads; NONE drops a message, as
         IH_MAP and REPLACE_CMD are dropped.  A plugin's own message is its own
         exception, claimed by the running operation's pack_message as tag 21
         (docs/USER_OPERATIONS.md, section 3). *)
      fun pack_opt (Minilang.New_Items items) =
            SOME (packPair (packInt, minilang_items_packer) (0, items))
        | pack_opt (Minilang.Goals goals) =
            (* Python side only reads the count (for SubgoalMaker's
               `new_subgoals_count`), not the term texts.  Packing just
               the length avoids calling `string_of_term` on every goal
               (expensive for large terms) and shrinks wire size.  The
               full term list stays on the ML side:
               Minilang.derived_subgoals_of reads it. *)
            SOME (packPair (packInt, packInt) (1, length goals))
        | pack_opt (Minilang.Consider_Case (kase, items)) =
            SOME (packPair (packInt, packPair (packString, minilang_items_packer)) (2, (kase, items)))
        | pack_opt (Minilang.Newly_Fixed vars) =
            SOME (packPair (packInt, packList (packPair (packString, packString)))
                           (6, map (apsnd string_of_type) vars))
        | pack_opt (Minilang.Internal exn) =
            (case exn of
               MiniLang_Agent.INTRO_BINDINGS {missing, auto_introduced, final} =>
                 SOME (packPair (packInt, packTuple3 (
                   MiniLang_Agent.pack_bindings,
                   MiniLang_Agent.pack_bindings,
                   MiniLang_Agent.pack_bindings
                 )) (3, (missing, auto_introduced, final)))
             | MiniLang_Agent.SIMPLIFY_FALLBACK_NOSYS =>
                 SOME (packInt 4)
             | MiniLang_Agent.SIMPLIFY_FALLBACK_ONCE_SIMPROC =>
                 SOME (packInt 9)
             | MiniLang_Agent.INTRO_STANDARDIZED =>
                 SOME (packInt 16)
             | MiniLang_Agent.SIMPLIFY_TARGETS_STALE names =>
                 SOME (packPair (packInt, packList packString) (11, names))
             (* (fact_name, pretty_printed_proposition) list *)
             | MiniLang_Agent.SPECIALIZE_RESULT result_facts =>
                 SOME (packPair (packInt, packList (packPair (packString, packString)))
                          (5, result_facts))
             | Minilang.PAT_COMPLETENESS_PROOF_OPENED => SOME (packInt 7)
             | Minilang.TERMINATION_PROOF_OPENED => SOME (packInt 8)
             | MiniLang_Agent.DEFINE_RESULT (name, ty) =>
                 SOME (packPair (packInt, packPair (packString, packString))
                          (10, (name, ty)))
             | Minilang.DROPPED_INSERTION_FACTS names =>
                 SOME (packPair (packInt, packList packString) (12, names))
             (* How many facts an interpretation brought in, when there were too
                many to inject into the local items.  They are all registered and
                reachable by name / `query`; this only tells the agent the count. *)
             | Minilang.INTERPRET_FACTS_COUNT n =>
                 SOME (packPair (packInt, packInt) (19, n))
             | MiniLang_Agent.SETUP_REWRITING_MAY_LOOP => SOME (packInt 13)
             | MiniLang_Agent.COMPUTE_RESULT (name, result) =>
                 SOME (packPair (packInt, packPair (packString, packString))
                          (14, (name, result)))
             (* (rendered proof text, (cpu_ms, wall_ms)): the ms pair nested in
                one slot, as at every wire carrying a Phi_Proof_Store.times. *)
             | Minilang.SH_PRF (prf, times) =>
                 SOME (packPair (packInt, packPair (packString, MiniLang_Agent.pack_times))
                          (15, (prf, times)))
             (* (assigned fact name, rendered proof text, (cpu_ms, wall_ms)) of a
                FactInTime just proven live — Python pastes it back into the
                op's fact field (stage 3a, D37; tag 20 author-approved
                2026-08-10). *)
             | MiniLang_Agent.FACT_PRF (name, prf, times) =>
                 SOME (packPair (packInt, packTuple3 (packString, packString, MiniLang_Agent.pack_times))
                          (20, (name, prf, times)))
             (* (cpu_ms, wall_ms) of a LIVE TACTIC's run — Python records it
                into the op at assembly (docs/TACTIC_DESIGN.md).  Without this
                branch the message would fall through to the user operation's
                claim below and be dropped silently. *)
             | MiniLang_Agent.TACTIC_TIMES times =>
                 SOME (packPair (packInt, MiniLang_Agent.pack_times) (22, times))
             | USED_LEMMAS names =>
                 SOME (packPair (packInt, packList packString) (23, names))
             | Agent_Hint.HINT_NOTICE {name, text} =>
                 SOME (packPair (packInt, packPair (packString, packString))
                          (17, (name, text)))
             | Minilang.DISCARDED_VARS pairs =>
                 SOME (packPair (packInt, packList (packPair (packString, packString)))
                          (18, pairs))
             | Minilang.CONCEPT_PREMISES_PROVED ns =>
                 SOME (packPair (packInt, packList packInt) (24, ns))
             | Minilang.CONCEPT_FACTS_IMPORTED names =>
                 SOME (packPair (packInt, packList packString) (25, names))
             | _ =>
                 Option.mapPartial (fn reg => #pack_message (#operation reg) exn) running_op
                 |> Option.map (fn p => packPair (packInt, I) (21, p)))
   in packList I o map_filter pack_opt
  end

local open Facts Minilang_Helper in
fun interval_to_string (FromTo (i,j)) = [string_of_int i, "-", string_of_int j]
  | interval_to_string (From i) = [string_of_int i, "-"]
  | interval_to_string (Single i) = [string_of_int i]
fun intervals_to_string ivs = "(" :: implode_with "," (map interval_to_string ivs) @ [")"]
fun FactRef_to_string (Named ((name, _), NONE)) = name
  | FactRef_to_string (Named ((name, _), SOME [])) = name
  | FactRef_to_string (Named ((name, _), SOME ivs)) = String.concat (name :: intervals_to_string ivs)
  | FactRef_to_string (Fact s) = String.concat ["\<open>", RPC_Pretty.trim_markup s, "\<close>"]
val pack_FactRef = packString o FactRef_to_string
end

val AoA_log_dir = Attrib.setup_config_string \<^binding>\<open>AoA_log_dir\<close>
      (fn _ =>
        let val user_home = getenv "ISABELLE_HOME_USER"
        in if user_home = "" then ""
           else user_home ^ "/log/AoA"
        end);

(* Read settings in the prover, not in the (possibly remote) Python host.
   An explicit empty declaration restores inheritance from settings. *)
val AoA_gen_thought = Attrib.setup_config_string \<^binding>\<open>AoA_gen_thought\<close> (K "")
val AoA_gen_english = Attrib.setup_config_string \<^binding>\<open>AoA_gen_english\<close> (K "")

fun generation_enabled ctxt option setting =
  let val (source, value) =
    (case Config.get ctxt option of
      "" => (setting, getenv setting)
    | value => (Config.name_of option, value))
  in
    if value = "" then false
    else Value.parse_bool value
      handle Fail msg => error (source ^ ": " ^ msg)
  end

(* Interactive retrieval mode:
   "no"             — direct results, no forking (default)
   "yes"            — fork-based interaction, fork can only answer
   "yes_recursive"  — fork-based interaction, fork can also search *)
val AoA_interactive_retrieval = Attrib.setup_config_string \<^binding>\<open>AoA_interactive_retrieval\<close>
      (K "no");
val _ = Config.register_rpc_option "AoA_interactive_retrieval"
          (Config.string_value AoA_interactive_retrieval);

(* Forking mode for retrieval interactions:
   "with_ctxt" (default)       — fork with opus, inheriting parent context
   "without_ctxt"              — fork with opus, no context inheritance
   "cheaper_no_ctxt"           — fork with sonnet, no context inheritance *)
val AoA_retrieval_forking = Attrib.setup_config_string \<^binding>\<open>AoA_retrieval_forking\<close>
      (K "with_ctxt");
val _ = Config.register_rpc_option "AoA_retrieval_forking"
          (Config.string_value AoA_retrieval_forking);

(* Whether the `aoa` method may READ from the proof cache.
   true (default) — consult both cache levels (L1 Python SQLite, L2 ML
   Phi_Proof_Store) before running the agent, replaying a hit if found.
   false           — bypass cache lookup entirely and always run the agent.
   Writing is unaffected: a finished proof is still stored into BOTH levels
   on success regardless of this option. *)
val AoA_read_proof_store = Attrib.setup_config_bool \<^binding>\<open>AoA_read_proof_store\<close>
      (K true);

(* Whether a finished proof is STORED into the caches on success.
   true (default) — write both store levels (L2 ML Phi_Proof_Store, L1 Python
   SQLite).
   false           — skip BOTH writes.  Reading is a separate toggle
   (AoA_read_proof_store). *)
val AoA_write_proof_store = Attrib.setup_config_bool \<^binding>\<open>AoA_write_proof_store\<close>
      (K true);

(* Whether the `write_memory` tool (save a reusable proof experience) is offered
   to the agent at all. true (default) — advertised as before. false — dropped
   from every advertised tool set (Python side), so it never appears in available
   tools, and the LearningTask memorize interaction becomes a no-op. Experience
   RETRIEVAL is gated by AoA_enable_read_memory below. *)
val AoA_enable_write_memory = Attrib.setup_config_bool \<^binding>\<open>AoA_enable_write_memory\<close>
      (K true);

(* Whether experience RETRIEVAL (`query kinds:["experience"]`) is active. true
   (default) — experience hits are fetched and merged into query results as before.
   false — the "experience" kind is stripped from every query and hidden from the
   query schema and the prompt (Python side), so no stored experience enters the
   agent's context. false requires AoA_enable_write_memory = false as well
   (write_memory's duplicate check would read experiences back); the Python entry
   point rejects the other combination. *)
val AoA_enable_read_memory = Attrib.setup_config_bool \<^binding>\<open>AoA_enable_read_memory\<close>
      (K true);

(* Whether the agent is offered Interpret_Locale (CONCEPT_A_MINILANG_PLAN 3.1). true (default)
   as before; false: the operation leaves the call's `edit` schema and the operations it
   accepts. A recorded proof replays either way. *)
val AoA_enable_locale = Attrib.setup_config_bool \<^binding>\<open>AoA_enable_locale\<close> (K true);

(* Whether an AoA Have tries session Concept's search on its goal and imports the concept facts
   of its result (CONCEPT_A_MINILANG_PLAN 3.1). In force only where the theory has the interface
   Concept.minilang: true (default) does not enable it elsewhere. A recorded proof replays either
   way. *)
val AoA_auto_use_concept = Attrib.setup_config_bool \<^binding>\<open>AoA_auto_use_concept\<close>
      (K true);

fun make_invocation_id () =
  let val ms = Time.toMilliseconds (Time.now ())
      val ser = serial ()
      val hex_ms = Int.fmt StringCvt.HEX ms
      val hex_ser = Int.fmt StringCvt.HEX ser
      val hex_ms_last9 = String.substring (hex_ms, Int.max (0, String.size hex_ms - 9), Int.min (9, String.size hex_ms))
   in String.concat [hex_ms_last9, "_", hex_ser]
  end

end

(* The tactic whitelist (docs/TACTIC_DESIGN.md):
     declare [[AoA_tactics add: simp ‹rewrite the goal with the simplifier›
                                induction ‹prove by induction on a variable› shown_in: prompt]]
   From the full method name to the interpretation the agent sees and whether
   the entry is shown in the prompt (else offered through `query`).  The mode
   defaults to `add:`; `del:` removes names; the last declaration of a name
   wins.  Theory data only: nothing reaches Python at declare time; the
   whitelist travels with each AoA call (raw_AoA), and the Tactic operation
   exists in a call iff the whitelist is non-empty. *)
structure AoA_Tactics = Generic_Data(
  type T = {interpretation: string, in_prompt: bool} Symtab.table
  val empty = Symtab.empty
  val merge = Symtab.join (K snd)
)

type tactic_entry = {name: string, full: string, interpretation: string, in_prompt: bool,
                     key: Universal_Key.universal_key}

(* The agent-visible name of a method: the shortest name that resolves back to
   the full name.  Plain extern would give `HOL.simp`, Pure declaring a `simp`
   too. *)
fun agent_method_name ctxt = Name_Space.extern_shortest ctxt (Method.method_space (Context.Proof ctxt))

fun tactics_of ctxt : tactic_entry list =
  let val context = Context.Proof ctxt
   in Symtab.fold (fn (full, {interpretation, in_prompt}) =>
        cons {name = agent_method_name ctxt full, full = full,
              interpretation = interpretation, in_prompt = in_prompt,
              key = #1 (Universal_Key.key_of_method context full)})
        (AoA_Tactics.get context) []
      |> sort_by #name
  end

(*one entry, its name resolved in ctxt: the one step of the declaration and of the ML entry*)
fun add_tactic ctxt (name, entry) =
  AoA_Tactics.map (Symtab.update (Method.check_name ctxt name, entry))

fun add_tactics entries context =
  let val ctxt = Context.proof_of context
   in fold (fn (name, entry) => add_tactic ctxt ((name, Position.none), entry)) entries context end

local
  val mode =
    Args.del -- Args.colon >> K false || Scan.optional (Args.add -- Args.colon >> K true) true
  val shown_in =
    Scan.optional
      (Args.$$$ "shown_in" -- Args.colon |-- (Args.$$$ "prompt" >> K true || Args.$$$ "query" >> K false))
      false
  (*the interpretation must be a cartouche: Parse.embedded would take the next name for it*)
  fun add_entry ctxt =
    Parse.name_position -- Parse.cartouche -- shown_in
    >> (fn ((name, interpretation), in_prompt) =>
          add_tactic ctxt (name, {interpretation = interpretation, in_prompt = in_prompt}))
  fun del_entry ctxt =
    Parse.name_position >> (fn name => AoA_Tactics.map (Symtab.delete_safe (Method.check_name ctxt name)))
in
val _ =
  Theory.setup
   (Attrib.setup \<^binding>\<open>AoA_tactics\<close>
      ((Args.context -- Scan.lift mode) :|-- (fn (ctxt, is_add) =>
          Scan.repeat1 (Scan.lift (if is_add then add_entry ctxt else del_entry ctxt)))
       >> (fn decls => Thm.declaration_attribute (fn _ => fold I decls)))
      "the tactics AoA's Tactic operation may apply, each with its interpretation")
end

(* The Minilang configuration shared by live agent runs and replay (D35):
   `aoa_replay` must interpret a recorded op stream under the exact same
   Minilang semantics the recording session used, so both entries call this
   one function.  The only conditional put (`auto_interpret_for_embedding`)
   stays with the raw_AoA caller — replay never touches the semantic DB. *)
fun configure_for_minilang ctxt = ctxt
      |> Config.put Minilang.strict_end true    (*hard constraint, D32*)
      |> Config.put Minilang.counter_mode "none"
      |> Config.put Minilang.INTRO_mk_block true
      (* Keep `transparent_intro` off so `CONSIDER' = CONSIDER'i ∘
         TRANSPARENT_INTRO'` does NOT invoke INTRO' internally.  If it
         did, INTRO'' would emit a second `Goals` for the same
         CONSIDER op and break the Python SubgoalMaker invariant that
         every operation emits `Goals` exactly once.  Default is
         already `false` (library/proof.ML:389); we set it explicitly
         as belt-and-suspenders. *)
      |> Config.put Minilang.transparent_intro false
      |> Config.put Minilang.auto_deconflict_bound true
      |> Config.put Minilang.deconflict_case_fixes true
      |> Config.put Minilang.high_auto_mode true
      |> Config.put Minilang.auto_calculation false
      |> Config.put Printer.show_markup false
      (* The agent sees no term bindings, so terms are printed with none folded
         (Show_Term_Bindings); its ?x keeps the meanings it has in Minilang. *)
      |> Config.put Show_Term_Bindings.show_term_bindings false
      |> Config.put Phi_Proof_Store.enable_proof_store false
      (* Under `subgoals`, an induction / case-split rule with
       * `consumes > 0` and insufficient `using` facts yields
       * `Prem<i>` subgoals for the agent to discharge through its
       * normal proof flow, instead of erroring out. Schematic vars
       * in those premises trigger an instantiation prompt on the
       * Python side before induction runs. *)
      |> Config.put Minilang.consumes_policy "subgoals"
      (* Auto-insert is disabled on the agent path: the Induction
       * tool arg carries an explicit `facts_to_generalize` field,
       * giving the LLM control over which local facts flow into
       * the induction hypothesis. Letting auto-insert also fire
       * would silently expand that set and mask over-selection
       * mistakes. The ML-level mechanism in library/proof.ML
       * stays intact for non-agent callers. *)
      |> Config.put Minilang.induct_auto_insert_facts false


(*** Task ***)

(* The two built-in tasks, registered in agent_plugin.ML as a plugin's are.
   The payload is already in wire form; the call sends (name, payload). *)
val usual : MiniLang_Agent_Plugin.task =
  {name = "usual", payload = MessagePackBinIO.Pack.packString ""}
fun learning isar_proof : MiniLang_Agent_Plugin.task =
  {name = "learning", payload = MessagePackBinIO.Pack.packString isar_proof}


(*** The AoA gate (D8/D16) ***)

(* Sits in raw_AoA's entry — the point where an agent would actually start — so
   every caller hits it, including the learning App's direct raw_AoA call.
   Replay is NEVER gated (D29): store-hit replay and `aoa_replay` run before or
   outside this function. *)
fun aoa_allowed () =
      (case #2 (Dialogue.frontend_identity ()) of SOME b => b | NONE => false)
      orelse getenv "AOA_ALLOW_NONINTERACTIVE" = "yes"

(* §6.1 finalized copy, raised at the closed gate.  Line breaks are part of the
   finalized text — keep Pretty.str lines verbatim. *)
fun gate_error (ctxt, sequent) =
  let val thy = Proof_Context.theory_of ctxt
      val store_path = Phi_Proof_Store.store_path thy
      val goal_pretty =
        (case Thm.prems_of sequent of
           x :: _ => Syntax.pretty_term ctxt x
         | [] => Syntax.pretty_term ctxt (Thm.prop_of sequent))
   in error (Pretty.string_of (Pretty.chunks [
        Pretty.str "Unproved obligation, and no usable proof to replay.",
        Pretty.str "",
        Pretty.str ("  theory:     " ^ Context.theory_long_name thy),
        Pretty.block [Pretty.str "  goal:       ", goal_pretty],
        Pretty.str "",
        Pretty.str "The proof store holds no usable proof for this obligation, and the AoA prover is",
        Pretty.str "restricted to interactive editing.",
        Pretty.str "",
        Pretty.str "  If you are an author of this development",
        Pretty.str "    Open the theory in jEdit or VSCode and evaluate it: AoA will search for a proof and",
        Pretty.str ("    record it in " ^ Path.implode store_path ^ "."),
        Pretty.str "    To let AoA run in batch mode instead, set AOA_ALLOW_NONINTERACTIVE=yes.",
        Pretty.str "",
        Pretty.str "  If you are a user of this redistributed package",
        Pretty.str "    The package ships an incomplete or outdated proof store. Please ask the author to",
        Pretty.str "    provide one that covers this theory."
      ]))
  end


(*** D34/D64: the deterministic preprocessing segments, shared verbatim by
     raw_AoA (recording) and the aoa_replay method (re-run on replay).  The
     nondeterministic split segment between them is NOT here: recording uses
     Goal_Preprocess.preprocess_split_recorded, replay executes the recorded
     script. ***)

(* Segment 1 — unfold locale/class instance goals (needs `standard`). *)
fun standard_tac_segment ctxt sequent =
  if Phi_Sledgehammer_Solver.need_standard_tac ctxt sequent
  then (case SINGLE (Classical.standard_tac ctxt []) sequent of
          SOME st' => st'
        | NONE => sequent)
  else sequent

(* Segment 3 — S12-S14: when several top-level subgoals share a schematic
   variable, AoA's per-subgoal proof trees would instantiate it independently
   and the final replay fails only after the whole budget is spent.  Merge such
   subgoals into ONE goal before anything else sees them: atomize each subgoal
   into a HOL proposition and conjoin with HOL.conj (SplitConjs can split those
   back; Pure `&&&` it cannot).  The state is rebuilt by kernel forward
   construction, so it still proves the ORIGINAL conclusion and the exit path
   is untouched.  The store key is computed by the caching layer on the goal
   BEFORE any preprocessing (D59), so only `Minilang.INIT` must still see the
   merged goal — a pure function of (ctxt, sequent), so replay's re-run
   reproduces the recorded state verbatim (D64). *)
fun merge_segment ctxt0 sequent =
  let val prems = Thm.prems_of sequent
      (* Sharing is keyed on indexed names (term and type variables alike),
         matching Minilang.INIT's rejection predicate exactly — so on this
         path every state INIT would reject gets merged (or gives up
         cleanly) before INIT ever sees it. *)
      fun var_names t = distinct (op =)
            (map #1 (Term.add_vars t []) @ map #1 (Term.add_tvars t []))
      fun shares (t1, t2) =
        exists (member (op =) (var_names t2)) (var_names t1)
      fun any_shared [] = false
        | any_shared (t :: ts) =
            exists (fn t' => shares (t, t')) ts orelse any_shared ts
  in if length prems < 2 orelse not (any_shared prems) then sequent
     else let
       fun give_up () = raise Agent_Give_Up ("technical_failure",
             "The goal has multiple subgoals sharing schematic variables \
             \and could not be merged into one.", zero_cost)
       val atomized =
         case SINGLE (ALLGOALS (My_Object_Logic.full_atomize_tac {strict=true} ctxt0)) sequent of
           SOME st => st
         | NONE => give_up ()
       (* Freeze schematics: Thm.assume rejects schematic hypotheses. *)
       val ((_, [atomized']), ctxt') = Variable.import true [atomized] ctxt0
       val props = map (fn t => HOLogic.dest_Trueprop t
                                handle TERM _ => give_up ())
                       (Thm.prems_of atomized')
       val conj_ct = Thm.cterm_of ctxt'
                       (HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj props))
       val cj = Thm.assume conj_ct
       fun conjuncts 1 th = [th]
         | conjuncts k th =
             (th RS @{thm conjunct1}) :: conjuncts (k - 1) (th RS @{thm conjunct2})
       val merged' =
         fold (fn th => fn st => Thm.implies_elim st th)
              (conjuncts (length props) cj) atomized'
         |> Thm.implies_intr conj_ct
    in case Variable.export ctxt' ctxt0 [merged'] of
         [th] => th
       | _ => give_up ()
    end
  end


(* The AoA boundary's conclusion restore (stage 4e).  The round trip below
   beta-contracts the protected conclusion (two sources: concl_conv's iso
   conversions and protect_goals' rewr_conv), which would fail async_prove's
   alpha-only implies_elim; the conversion undoes exactly that.

   Instantiation is KEPT, not undone: a sync-path run may legitimately
   instantiate a schematic occurring in the conclusion (INST_GOAL_VARS,
   ordinary rule resolution), and merge_segment re-generalises conclusion Vars
   at a fresh index (its kernel forward construction raises the maxidx, so
   Variable.export lands at maxidx+1).  alpha_beta_eta_inst_conv restores the
   captured shape UNDER that instantiation, so both cases now restore instead
   of being dropped.

   Still tolerant: an unforeseen divergence hands the theorem back unrestored
   (the pre-4e behaviour) rather than failing a proof that already cost a full
   agent budget.  Nothing is lost — schematic goals never reach the async path
   (async_prove's guard sends them back to sync), and an async divergence is
   still reported loudly by fork_state's aconv assertion. *)
fun restore_concl orig th =
  Conv.fconv_rule (Phi_Conv.alpha_beta_eta_inst_conv orig) th
  handle THM _ => th

(*** IsaMini.retrieve_entity — renders entities against a caller-chosen context.
     Lifted out of raw_AoA (2026-08-23) so the query_by_name RPC can install it
     too; the context arrives through a context_unpacker, the standard idiom of
     Isabelle_RPC/Tools/context.ML.  A bare-string ctxt slot still decodes as
     SOME via unpackOption, so the AoA search path's wire format is unchanged. ***)

local open MessagePackBinIO.Pack MessagePackBinIO.Unpack in

fun abbreviations_in_term ctxt consts term =
  let val contracted = singleton (Syntax.uncheck_terms ctxt) term
  in Term.fold_aterms (fn Const (name, _) =>
        (fn acc =>
          if is_some (try (Consts.the_abbreviation consts) name)
          then insert (op =) name acc
          else acc)
      | _ => I) contracted []
  end

(* Builds the system-rule membership tables for ctxt and returns the role
   classifier over them.  raw_AoA calls this once per run (its init-time
   context) and hands the cached result in; the query_by_name RPC passes this
   function itself, so its tables are built from the unpacked context, lazily,
   only when a theorem-kind entity is actually retrieved. *)
fun make_thm_roles ctxt =
  let
    (* All three rule sets use iNet keyed by proposition + aconv post-filter.
       Name-based matching is unreliable: the simpset stores rrule names from
       add-time (via Thm.get_name_hint), which can differ from the fact-table
       name after Global_Theory.name_thms unofficial2 renaming; classical_rule
       derivation strips hints for intro/elim.  For simp, the rrule propositions
       are meta-equalities produced by mksimps — at query time we apply mksimps
       to the queried theorems before matching. *)
    val simp_rule_net : term iNet.net =
      fold (fn (_, thm) =>
        let val p = Thm.prop_of thm
        in iNet.insert_term_safe (op aconv) (p, p) end)
        (#simps (Raw_Simplifier.dest_ss (simpset_of ctxt))) iNet.empty
    val (intro_rule_net : term iNet.net, elim_rule_net : term iNet.net) =
      let (* Declared (original) forms.  Unlike the 2024 nets, dest rules are
             NOT make_elim'd here, so a queried dest theorem now matches the
             elim net and gets the "elim" role (2024 silently never matched
             dest rules because the stored form was the hint-stripped
             make_elim derivative). *)
          fun rules is_elim =
            map #1 (Classical.dest_decls ctxt (fn (_, {kind, ...}) =>
                Bires.kind_is_elim kind = is_elim andalso not (Bires.kind_extra kind)))
          fun build_net thms =
            fold (fn thm =>
              let val p = Thm.prop_of thm
              in iNet.insert_term_safe (op aconv) (p, p) end) thms iNet.empty
      in (build_net (rules false), build_net (rules true))
      end
    fun in_rule_net net prop =
      exists (fn stored => prop aconv stored) (iNet.match_term net prop)
  in
    fn thms =>
      let val props = map Thm.prop_of thms
          val simp_props = maps (fn thm =>
                the_default [] (try (map Thm.prop_of o Raw_Simplifier.mksimps ctxt) thm)) thms
      in (if exists (in_rule_net simp_rule_net) simp_props then ["simp"] else []) @
         (if exists (in_rule_net intro_rule_net) props then ["intro"] else []) @
         (if exists (in_rule_net elim_rule_net) props then ["elim"] else [])
      end
  end

fun make_retrieve_entity_callback (mk_roles : Proof.context -> thm list -> string list)
    (ctxt_unpack : Context_Callbacks.context_unpacker) : Remote_Procedure_Calling.callback' =
  Remote_Procedure_Calling.mk_callback {
  name = \<^unchecked_name>\<open>IsaMini.retrieve_entity\<close>,
  on_interrupt = Remote_Procedure_Calling.Reraise,
  arg_schema = unpackPair (ctxt_unpack,
    unpackList (unpackPair (Universal_Key.unpack_entity_kind, unpackString))),
  ret_schema = packList (packPair
      (packOption (packTuple5 (packString, packList packString,
                               packList packString, packList packString, packBool)),
       packOption packString)),
  function = (fn (gctx, entities) =>
    let (* the caller's context: printed for the agent and unchecked for abbreviations,
           with no term bindings folded (Show_Term_Bindings) *)
        val ctxt = Context.proof_of gctx
          |> Config.put Show_Term_Bindings.show_term_bindings false
        val thy = Proof_Context.theory_of ctxt
        (* built at most once per invocation, and only if a theorem-kind
           entity is actually retrieved *)
        val roles = Lazy.lazy (fn () => mk_roles ctxt)
        val SOT = MiniLang_Agent.string_of_term ctxt
        val SOTy = MiniLang_Agent.string_of_type ctxt
        val facts = Proof_Context.facts_of ctxt
        (* `global_facts` enumerates only facts visible at the
         * theory level; a `full_name` that does NOT resolve here
         * must have come from the local proof context (assms, IH,
         * named `have`, locale-internal fixes). Used to classify
         * theorem-kind retrievals as local vs global — the
         * `facts_to_generalize` field on the Induction tool
         * filters out globals. *)
        val global_facts = Global_Theory.facts_of thy
        val const_space = Proof_Context.const_space ctxt
        val consts = Proof_Context.consts_of ctxt
        val type_space = Proof_Context.type_space ctxt
        val class_space = Proof_Context.class_space ctxt
        val locale_space = Locale.locale_space thy
        (* Returns (entity, diagnostic).  The three ways a theorem
         * reference can fail to yield an entity are kept apart: an
         * unknown name gets no diagnostic (Python words it), an
         * out-of-range index gets one, and a name bound to zero
         * theorems is a legitimate empty answer, not a failure.
         * Branch on the index FIRST — `null thms` cannot tell an empty
         * collection apart from an out-of-range index into one. *)
        fun retrieve_thm name =
          let val (base_name, idx_opt) = Theory_Structure.parse_thm_name name
              val full_name = Facts.intern facts base_name
          in case Facts.lookup (Context.Proof ctxt) facts full_name of
               NONE => (NONE, NONE)
             | SOME {thms, ...} =>
               let
                 val base_extern = Facts.extern ctxt facts full_name
                 fun found sel short_name =
                   let val thms' = map (Thm.transfer thy) sel
                       val abbrevs = distinct (op =) (maps
                            (abbreviations_in_term ctxt consts
                              o Thm.prop_of) thms')
                       val is_local =
                          not (is_some (Facts.lookup (Context.Theory thy)
                                          global_facts full_name))
                    in (SOME (short_name,
                              map (SOT o Thm.prop_of) thms',
                              Lazy.force roles thms',
                              abbrevs,
                              is_local),
                        NONE)
                   end
                in case idx_opt of
                     NONE => found thms base_extern
                   | SOME i =>
                       if i >= 1 andalso i <= length thms
                       then found [nth thms (i - 1)]
                                  (Thm_Name.print (base_extern, i))
                       else (NONE, SOME (Universal_Key.out_of_range_msg
                                           base_extern i (length thms) " here"))
               end
          end
        fun retrieve (Universal_Key.TheoremK, name) = retrieve_thm name
          | retrieve (Universal_Key.IntroductionRuleK, name) = retrieve_thm name
          | retrieve (Universal_Key.EliminationRuleK, name) = retrieve_thm name
          | retrieve (Universal_Key.InductionRuleK, name) = retrieve_thm name
          | retrieve (Universal_Key.CaseSplitRuleK, name) = retrieve_thm name
          | retrieve (Universal_Key.ConstantK, name) =
              (* intern_declared, not plain intern: a declared-but-shadowed full
                 internal name must resolve here too, so its "??." extern short
                 name reaches the display step's suppression instead of silently
                 degrading to the stored rendering (ruled 2026-08-24). *)
              let val cname = Universal_Key.intern_declared const_space name in
              if Name_Space.declared const_space cname then
                let val short = Name_Space.extern ctxt const_space cname
                    val T = Consts.the_constraint consts cname
                    val abbrevs = if is_some (try (Consts.the_abbreviation consts) cname)
                                  then [cname] else []
                in (SOME (short, [SOTy T], [], abbrevs, false), NONE) end
              else
                (case Variable.lookup_fixed ctxt name of
                  SOME fq_name =>
                    (SOME (Variable.revert_fixed ctxt fq_name,
                      (case Variable.default_type ctxt fq_name of
                         SOME T => [SOTy T]
                       | NONE => []),
                      [], [], true), NONE)
                | NONE => (NONE, NONE))
              end
          | retrieve (Universal_Key.TypeK, name) =
              (SOME (Name_Space.extern ctxt type_space name, [], [], [], false), NONE)
          | retrieve (Universal_Key.ClassK, name) =
              (SOME (Name_Space.extern ctxt class_space name, [], [], [], false), NONE)
          | retrieve (Universal_Key.LocaleK, name) =
              (SOME (Name_Space.extern ctxt locale_space name, [], [], [], false), NONE)
          | retrieve (Universal_Key.MethodK, name) =
              (SOME (agent_method_name ctxt name, [], [], [], false), NONE)
          | retrieve (Universal_Key.Theorem_CollectionK, name) =
              (* Collection entity: render name + up to 3 member props, with a
                 "... (N more)" sentinel when there are more.  dynamic_fact_members
                 returns NONE for a stale/non-collection (non-dynamic) name, which
                 drops this entity from the result. *)
              let val full = Facts.intern facts name
              in case Context_Callbacks.dynamic_fact_members (Context.Proof ctxt) facts full of
                   NONE => (NONE, NONE)
                 | SOME members =>
                     let val n = length members
                         val shown = map (SOT o Thm.prop_of) (take 3 members)
                         val props = if n > 3
                                     then shown @ ["... (" ^ string_of_int (n - 3) ^ " more)"]
                                     else shown
                     in (SOME (Facts.extern ctxt facts full, props, [], [], false), NONE) end
              end
    in map (fn e => the_default (NONE, NONE) (try retrieve e)) entities end),
  timeout = NONE
}

end (*local*)

(*** The blob codec (D41): the one encoder, used by raw_AoA, and the one decoder,
     used by aoa_replay_method.  base64 of msgpack (split script, op stream). ***)

fun encode_blob thy (split_script, xcmds) =
  MiniLang_Agent.bytes_of_output
    (MessagePackBinIO.Pack.packPair
       (MessagePackBinIO.Pack.packString, MessagePackBinIO.Pack.packList (MiniLang_Agent.xcmd_packer thy))
       (split_script, xcmds))
  |> Byte.bytesToString |> Bytes.string |> Base64.encode |> Bytes.content

fun decode_blob thy b64 =
  b64 |> Bytes.string |> Base64.decode |> Bytes.content
      |> Byte.stringToBytes |> MiniLang_Agent.instream_of_bytes
      |> MessagePackBinIO.Unpack.unpackPair
           (MessagePackBinIO.Unpack.unpackString,
            MessagePackBinIO.Unpack.unpackList (MiniLang_Agent.xcmd_unpacker thy))
      |> #1

fun check_looping_rules get_state (state_id, fact_names, simplify_goal, premise_names) =
  let
    val s0 = get_state state_id
    val ctxt = Minilang.context_of s0
    val thy = Proof_Context.theory_of ctxt
    val SOT = MiniLang_Agent.string_of_term ctxt
    val facts_thms = map (fn name =>
      the_default [] (try (MiniLang_Agent.read_thms ctxt) name)) fact_names
    val search_terms =
      (if simplify_goal then
         [Logic.strip_imp_concl (Thm.prop_of (Minilang.leading_proof_sequent_of s0))]
       else []) @ map Thm.prop_of (Minilang.resolve_simplify_premises ctxt premise_names)
    (* For each fact, check if any simp rule loops *)
    val results = map_index (fn (i, thms) =>
      let val meta_rules = maps (Raw_Simplifier.mksimps ctxt) thms
          val looping_rules = filter (fn meta_eq =>
            Looping_Simp.simp_rule_may_loop
              {only_check_local = false, ignore_cond = false, local_ignore_cond = true,
               schematize_local_frees = false}
              ctxt (Thm.prop_of meta_eq)
          ) meta_rules
      in
        if null looping_rules then NONE
        else
          let (* Find matching subterms in target terms *)
              val lhss = map_filter (fn rule =>
                SOME (fst (Logic.dest_equals
                  (Logic.strip_imp_concl (Thm.prop_of rule))))
                handle TERM _ => NONE) looping_rules
              val matches = distinct (fn (a, b) => Term.aconv (a, b))
                (flat (map (fn lhs =>
                  flat (map (PLPR_Pattern.find_matching_subterms thy [] lhs) search_terms)
                ) lhss))
              val rule_pretty = SOT (Thm.prop_of (hd thms))
          in SOME (i, rule_pretty, map (fn t => (SOT t, t)) matches)
          end
      end) facts_thms
  in map_filter I results end
  handle Minilang.OPR_FAIL (Minilang.INVALID_OPR, msg) => error (RPC_Pretty.trim_markup msg)
       | ERROR msg => error (String.concat ["Error: ", msg])

(* ContextExtended adds these facts after enumeration.  Apply the live
   theorem filters here too.  Enumeration reports the warnings once. *)
fun contextual_thms cache filters s =
  let
    val ctxt = Minilang.context_of s
    val context = Context.Proof ctxt
    val matches =
      (case filters of
        NONE => K true
      | SOME (exclude, terms, types, include_thys, names) =>
          let
            val name_ok = Context_Callbacks.mk_name_filter names
            val (scope_ok, _) =
              Context_Callbacks.mk_thm_scope_filter context context false exclude include_thys
            val (ts, Ts, _) = Context_Callbacks.parse_patterns context (terms, types)
            val prop_ok = Context_Callbacks.mk_prop_pattern_matcher ctxt ts Ts
          in fn (display, thm) =>
            name_ok display andalso
            scope_ok (map #1 (#2 (Universal_Key.thm_constituents context thm))) andalso
            prop_ok (Thm.full_prop_of thm)
          end)
    val resolve = Universal_Key.key_of_theorem (SOME cache) context
    fun entry (name, _) =
      let val (key, thm, _, _, display) = resolve name
      in if matches (display, thm) then SOME (key, name) else NONE end
  in
    (case Minilang.leading_goal_data s of
      (SOME ((_, facts), _), _) => map_filter entry facts
    | (NONE, _) => [])
  end

(* raw_AoA: what it does and returns is in the signature comment above its declaration. *)
fun raw_AoA {driver, minilang_cfg, budget, invocation_id, task, user_operations} (ctxt0, sequent0) =
  let open MessagePackBinIO.Pack MessagePackBinIO.Unpack Remote_Procedure_Calling
      (* THE GATE — first cell of the body (12.18).  Test drivers pass: no LM
         behind them (author ruling 2026-08-10). *)
      val () = if aoa_allowed () orelse is_test_driver driver then ()
               else gate_error (ctxt0, sequent0)
      (* Captured at receipt, restored (tolerantly) at hand-back — see
         restore_concl above for why the restore may legitimately not apply. *)
      val orig_concl = Drule.strip_imp_concl (Thm.cprop_of sequent0)
      val thy = Proof_Context.theory_of ctxt0
      val cfg : cfg = (minilang_cfg, budget)
      (* The call's user operations and its task (docs/USER_OPERATIONS.md,
         section 5.2): their registrations first, so that an unknown name is
         refused before anything runs; their Python packages are loaded after
         IsaMini.AoA, so the imports and the checks they make happen now. *)
      val active_operations = MiniLang_Agent_Plugin.active_operations thy user_operations
      val task_packages = #python_packages (MiniLang_Agent_Plugin.the_task thy (#name task))
      val _ = Remote_Procedure_Calling.load
                (\<^unchecked_name>\<open>IsaMini.AoA\<close> :: distinct (op =) (maps #python_packages active_operations @ task_packages))

      (* The three preprocessing segments, timed as one block: prep_time is
         the entry's share of the recorded replay cost (D61 — what a replay
         will spend, not what this search spent). *)
      val (prep_time, (sequent, split_script)) =
        Phi_Proof_Store.timing (fn () =>
          let val st1 = standard_tac_segment ctxt0 sequent0
              val (st2, split_script) = Goal_Preprocess.preprocess_split_recorded ctxt0 st1
              val st3 = merge_segment ctxt0 st2
           in (st3, split_script) end) ()

      (* Shared state for all callbacks *)
      val counters = {
        prem_counter = Synchronized.var "prem_counter" 0
      } : MiniLang_Agent.counters
      val replay_mode = Unsynchronized.ref false
      (* The config of the moment it is read -- live or replay, as Python has
         set the mode: one function for every callback and for the plugins. *)
      fun current_config () : MiniLang_Agent.config =
        let val (cfg', budget) = cfg
         in (cfg', budget, counters,
             if !replay_mode then MiniLang_Agent.REPLAY else MiniLang_Agent.LIVE)
        end
      val messages = Unsynchronized.ref []
      fun listen_report msg = messages := msg :: !messages
      fun clean_report () =
        let val ret = rev (!messages)
         in messages := []; ret end

      (* Configure context (D35 shared function; the 14th, conditional put
         stays here with the caller) *)
      val ctxt = configure_for_minilang ctxt0
      val (agent_cfg, _) = cfg
      val ctxt = case #auto_interpret_for_embedding agent_cfg of
                    SOME v => Config.put Semantic_Store.auto_interpret_for_embedding v ctxt
                  | NONE => ctxt

      val global_context = global_context_of (ctxt, sequent)
      val s0 = Minilang.INIT ctxt sequent
      val state = Unsynchronized.ref (Symtab.make [("$init", s0)])

      (* Helper: Get state from table *)
      fun get_state state_id =
        case Symtab.lookup (!state) state_id of
          SOME s => s
        | NONE => error "beginning_state_not_found"

      val agent_context_unpacker : Context_Callbacks.context_unpacker =
        fn src =>
          case MessagePackBinIO.Unpack.unpackOption MessagePackBinIO.Unpack.unpackString src of
            (NONE, src') => (Context.Proof ctxt, src')
          | (SOME sid, src') =>
              (Context.Proof (Minilang.context_of (get_state sid)), src')

      (* Local callback definitions - all share state, counters, messages via closure *)

      (* A breakdown (Exn.Interrupt_Breakdown) in the agent's proof work is that
         work's failure, and the agent goes on; a proper interrupt ends the run.
         model.py's Obvious recognises the sentence. *)
      fun breakdown_as_error site f x =
        (case Exn.capture f x of
           Exn.Exn exn =>
             if Interrupt_Family.all_breakdown exn then
               (Exception_Log.record_breakdown site exn;
                error "Isabelle stopped in the middle of this, without an error message. \
                  \It probably ran out of stack space; a looping simp rule is a common cause.")
             else Exn.reraise exn
         | Exn.Res y => y)

      (* Thm_Deps builds a lookup across the whole theory graph. Share it
         within this call, without carrying the live theory into another run. *)
      val base_deps = Lazy.lazy (fn () => Thm_Deps.thm_deps thy)

      fun used_lemmas opr s0 s1 msgs =
        let
          val ctxt = Minilang.context_of s1
          val thy' = Proof_Context.theory_of ctxt
          fun deps thms =
            if Context.eq_thy (thy, thy') then Lazy.force base_deps thms
            else Thm_Deps.thm_deps thy' thms

          (* Derive, Chaining and Compute prove new facts without changing
             the leading sequent. Resolve the names in their reports with
             the existing local binding / group selector rules. *)
          fun results (Minilang.Internal (MiniLang_Agent.SPECIALIZE_RESULT xs)) = map fst xs
            | results (Minilang.Internal (MiniLang_Agent.COMPUTE_RESULT (name, _))) = [name]
            | results _ = []
          fun noted () = deps (Minilang.resolve_simplify_premises ctxt (maps results msgs))

          (* A solved goal still has a leading HHF, including the final
             theorem. Compare derivation identities before and after the
             step, equally for a fresh HAMMER and a cached method replay. *)
          fun added () =
            let
              val st0 = Minilang.leading_proof_sequent_of s0
              val st1 = Minilang.leading_proof_sequent_of s1
              val prior = Intset.make (map (#serial o fst) (deps [st0]))
            in filter_out (Intset.member prior o #serial o fst) (deps [st1]) end

          (* Never compare across END/NEXT: the restored frame can contain
             earlier steps that were absent from the just-closed frame. *)
          val used =
            (case opr of
               MiniLang_Agent.HAMMER _ => added ()
             | MiniLang_Agent.TACTIC _ => added ()
             | MiniLang_Agent.SIMPLIFY _ => added ()
             | MiniLang_Agent.UNFOLD _ => added ()
             | MiniLang_Agent.RULE _ => added ()
             | MiniLang_Agent.CASE_SPLIT _ => added ()
             | MiniLang_Agent.INDUCT _ => added ()
             | MiniLang_Agent.CONCEPT_PREMISES _ => added ()
             | MiniLang_Agent.WITNESS _ => added ()
             | MiniLang_Agent.CONTRADICTION _ => added ()
             | MiniLang_Agent.SPLIT_CONJS => added ()
             | MiniLang_Agent.SPLIT_CONJS2 => added ()
             | MiniLang_Agent.USER _ => added ()
             | MiniLang_Agent.SPECIALIZE _ => noted ()
             | MiniLang_Agent.CHAINING _ => noted ()
             | MiniLang_Agent.COMPUTE _ => noted ()
             | _ => [])
        in map (Thm_Name.print o snd) used end

      val proof_opr_callback = {
        name = \<^unchecked_name>\<open>IsaMini.proof_opr\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackTuple3 (unpackString, unpackString, MiniLang_Agent.xcmd_unpacker thy),
        (* Third component: this op's ML-side times as (cpu_ms, wall_ms), raw as
           Phi_Proof_Store.timing measures them (D61).  The assembly verification
           replay sums them over the final op stream into assembled_isabelle_time;
           the write layer standardises the sum once. *)
        ret_schema = (fn (ctxt, running_op, msgs, flat_goal, times_ms) =>
          packTuple3 (minilang_message_packer ctxt running_op, minilang_flat_goal_packer ctxt,
                      packPair (packInt, packInt))
                     (msgs, flat_goal, times_ms)),
        function = (fn (from, to, opr) =>
          let val _ = Minilang.set_reporter listen_report
              (* this op's report starts empty: a message another callback left
                 since the last drain (e.g. a hint notice fired while validating
                 an instantiation answer) is not this op's (A3) *)
              val _ = messages := []
              val s0 = get_state from
              val site = \<^unchecked_name>\<open>IsaMini.proof_opr\<close>
              fun run () =
                let val (time, s1) =
                      Phi_Proof_Store.timing
                        (fn () => MiniLang_Agent.interpret (current_config ()) opr s0) ()
                    val ctxt' = Minilang.context_of s1
                    val msgs = clean_report ()
                    (* Advisory metadata only. A promise in an unfinished
                       derivation can make Thm.thm_deps unavailable. Do not
                       reject a successful operation or charge proof replay. *)
                    val msgs =
                      if !replay_mode then msgs
                      else
                        (case try (used_lemmas opr s0 s1) msgs of
                           SOME (names as _ :: _) =>
                             msgs @ [Minilang.Internal (USED_LEMMAS names)]
                         | _ => msgs)
                    (* the operation interpret_i ran, by the same lookup: its
                       pack_message may claim a message of this step *)
                    val running_op =
                      (case opr of
                         MiniLang_Agent.USER (name, _) =>
                           SOME (MiniLang_Agent_Plugin.the_operation
                                   (Proof_Context.theory_of (Minilang.context_of s0)) name)
                       | _ => NONE)
                    val answer = (ctxt', running_op, msgs, flat_goal_of s1,
                                  Phi_Proof_Store.ms_of_times time)
                    (* last: a failure anywhere above leaves the table as it was *)
                    val _ = state := Symtab.update (to, s1) (!state)
                 in answer end
              (* Only the final verification retries a step. Reuse s0 and discard
                 the failed attempt's reports, premise numbering and timing. *)
              fun replay () =
                let val counter = #prem_counter counters
                    val start = Synchronized.value counter
                 in case Exn.capture_body run of
                      Exn.Res answer => answer
                    | Exn.Exn exn =>
                        if Interrupt_Family.all_breakdown exn then
                          (Exception_Log.record_breakdown site exn;
                           messages := [];
                           Synchronized.change counter (K start);
                           run ())
                        else Exn.reraise exn
                end
              val result = Exn.capture_body (breakdown_as_error site (if !replay_mode then replay else run))
              (* Drain reporter messages on EVERY path: the success branch already
                 drained via clean_report, but a NOTICE pushed before a failure
                 (e.g. an Agent Hint notice fired during term checking) would
                 otherwise leak into the next op's report (A3). *)
              val _ = messages := []
           in Exn.release result
          end handle Minilang.OPR_FAIL (Minilang.PROOF_FAIL, msg) =>
              error (RPC_Pretty.trim_markup msg)
            | Minilang.OPR_FAIL (Minilang.INVALID_OPR, msg) =>
              error (RPC_Pretty.trim_markup msg)
            | Minilang.OPR_FAIL (Minilang.TERMLANG, msg) =>
              error (String.concat ["Syntax Error in Term Language.\n", RPC_Pretty.trim_markup msg])
            | Minilang.OPR_FAIL (Minilang.OTHER, msg) =>
              (* verbatim message: used e.g. by the Agent Hint Registry reject —
                 the term parsed fine, so no "Syntax Error" framing. *)
              error (RPC_Pretty.trim_markup msg)
            | MiniLang_Agent.FACT_IN_TIME_FAIL prop =>
              error (String.concat [
                "The following indicated fact is non-trivial, you must prove it manually:\n",
                RPC_Pretty.trim_markup (MiniLang_Agent.string_of_term (Minilang.context_of s0) prop)])
            | Phi_Sledgehammer_Solver.Auto_Fail _ =>
              error "Proof operation failed."
            | ERROR msg => error (RPC_Pretty.trim_markup msg)),
        timeout = NONE
      }

      val reset_state_callback = {
        name = \<^unchecked_name>\<open>IsaMini.reset_state\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackString,
        ret_schema = packUnit,
        function = (fn state_id =>
          (state := Symtab.delete_safe state_id (!state); ())),
        timeout = NONE
      }

      val set_replay_mode_callback = {
        name = \<^unchecked_name>\<open>IsaMini.set_replay_mode\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackBool,
        ret_schema = packUnit,
        function = (fn mode => replay_mode := mode),
        timeout = NONE
      }

      val lookup_fact_callback = {
        name = \<^unchecked_name>\<open>IsaMini.lookup_fact\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackList (unpackList (unpackPair (unpackBool, unpack_criterion)))),
        ret_schema = (fn (ctxt, rets) =>
          let val SOT = MiniLang_Agent.string_of_term ctxt
              (* Thm_Name.print emits the same wire format FactRef_to_string did:
                 "name" or "name(i)".  Find_Theorems returns Thm_Name.T since 2025. *)
           in packList (packPair (packString o Thm_Name.print, packString o SOT o Thm.prop_of)) rets
          end),
        function = (fn (state_id, criterions) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val check_criterion = check_criterion ctxt
              val rets =
                  maps (fn criterion =>
                        Find_Theorems.find_theorems ctxt
                            (SOME (Minilang.leading_proof_sequent_of s0))
                            (SOME 31) false
                            (map (apsnd check_criterion) criterion)
                     |> snd) criterions
               |> distinct (Thm.equiv_thm (Proof_Context.theory_of ctxt) o apply2 snd)
           in (ctxt, rets)
          end),
        timeout = SOME (Time.fromSeconds 30)
      }

      (* Pre-compute system rule membership tables from the init-time context (ctxt).
         These reflect the background theory's simp/intro/elim declarations, NOT any
         local additions made during the proof (e.g. local simp adds, using-facts).
         TODO: to track proof-local rule changes, the tables would need to be
         rebuilt per proof state from Minilang.context_of. *)
      val thm_roles = make_thm_roles ctxt

      val compute_bindings_callback = {
        name = \<^unchecked_name>\<open>IsaMini.compute_bindings\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackTuple3 (unpackString, unpackList unpackString, unpackList unpackString),
        ret_schema = MiniLang_Agent.pack_bindings,
        function = (fn (state_id, var_names, fact_names) =>
          let val s0 = get_state state_id
           in MiniLang_Agent.compute_bindings s0 var_names fact_names
          end handle Minilang.OPR_FAIL (Minilang.INVALID_OPR, msg) =>
              error (String.concat ["Bad operation: ", RPC_Pretty.trim_markup msg])),
        timeout = NONE
      }

      (* The automatic Intro decision (IsaMini/AoA/docs/AUTO_INTRO_DECISION.md):
         whether AoA inserts its automatic Intro on the state's leading goal. *)
      val decide_auto_intro_callback = {
        name = \<^unchecked_name>\<open>IsaMini.decide_auto_intro\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackString,
        ret_schema = packBool,
        function = (fn state_id => Auto_Intro.decide (get_state state_id)),
        timeout = NONE
      }

      val check_term_callback = {
        name = \<^unchecked_name>\<open>IsaMini.check_term\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackString),
        ret_schema = packTuple3 (packString,
                                 packList (packPair (packString, packString)),
                                 packList (packPair (packString, packString))),
        function = (fn (state_id, term) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val string_of_type = MiniLang_Agent.string_of_type ctxt
              val parsed_term = MiniLang_Agent.read_term ctxt term
              val term_type = Term.type_of parsed_term
              val type_string = string_of_type term_type
              val frees = Term.add_frees parsed_term []
                  |> map (fn (name, ty) =>
                            (Name.clean (Variable.revert_fixed ctxt name),
                             string_of_type ty))
              val vars = Term.add_vars parsed_term []
                  |> map (fn (name_idx, ty) =>
                          (Term.string_of_vname name_idx, string_of_type ty))
           in (type_string, frees, vars)
          end handle ERROR msg => error (String.concat ["Unparsed: ", msg])
            | TERM (msg, _) => error (String.concat ["Unparsed: ", msg])
            | TYPE (msg, _, _) => error (String.concat ["Unparsed: ", msg])),
        timeout = NONE
      }

      (* Pre-flight predicate for the auto-Intro-before-Induction feature:
       * does the induction `target` mention a free variable that is a
       * not-yet-introduced leading ∀/⋀ binder of the current goal?  Decided
       * entirely in one context: parse the target here, strip the leading
       * binders of THIS goal (raw Abs names, no deconflict), and check
       * membership — avoiding any cross-pipeline name reconciliation on the
       * Python side.  `Variable.is_fixed` excludes a target that is actually
       * an already-fixed (declarable) variable, which inducts fine. *)
      val induction_target_hits_binder_callback = {
        name = \<^unchecked_name>\<open>IsaMini.induction_target_hits_leading_binder\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackString),
        ret_schema = packBool,
        function = (fn (state_id, target) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
           in if not (MiniLang_Agent.check_need_intro s0) then false
              else
                let val target_term = MiniLang_Agent.read_term ctxt target
                    val frees = Term.add_frees target_term []
                    val goal = Thm.prop_of (Minilang.leading_proof_sequent_of s0)
                                 |> Logic.dest_implies |> fst
                    val (binders, _, _) = Minilang.strip_meta_and_hol_hhf goal
                    val binder_names = map fst binders
                 in exists (fn (nm, _) =>
                      not (Variable.is_fixed ctxt nm)
                      andalso member (op =) binder_names nm) frees
                end
          end handle ERROR _ => false
                   | TERM _ => false
                   | TYPE _ => false),
        timeout = NONE
      }

      val unfold_syntax_callback = {
        name = \<^unchecked_name>\<open>IsaMini.unfold_syntax\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackString),
        ret_schema = packTuple4 (packString, packString, packString, packString),
        function = (fn (state_id, term_str) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val parsed_term = MiniLang_Agent.read_term ctxt term_str
              val head = Term.head_of parsed_term
              val head_name = case head of Const (name, _) => name | _ => ""
              (* Head of the abbreviation-preserving (mode_abbrev) parse: when the
                 term's head is an abbreviation, this names the abbreviation
                 constant itself while head_name names its expansion's head.
                 "" when the abbrev parse fails or the head is not a Const. *)
              val abbrev_head =
                \<^try>\<open>
                  (case Term.head_of (MiniLang_Agent.read_term_abbrev ctxt term_str) of
                     Const (name, _) => name
                   | _ => "")
                 catch _ => ""\<close>
              val raw_display = MiniLang_Agent.string_of_term_main_syntax parsed_term
              val normal_display = MiniLang_Agent.string_of_term ctxt parsed_term
          in (head_name, raw_display, normal_display, abbrev_head)
          end handle ERROR msg => error (String.concat ["Unparsed: ", msg])
            | TERM (msg, _) => error (String.concat ["Unparsed: ", msg])
            | TYPE (msg, _, _) => error (String.concat ["Unparsed: ", msg])),
        timeout = NONE
      }

      (* Resolve a bare notation symbol (e.g. "*", "\<le>", "\<^sup>*") to the
         underlying constant name, covering all fixities via ordered probes:
         operator section, infix, prefix, postfix, then a simple binder form.
         The first probe that parses to a `Const` head wins (so e.g. "-" resolves
         to its infix reading, subtraction, before the prefix reading uminus).
         Probes parse in mode_abbrev: a notation attached to an abbreviation
         resolves to the abbreviation constant itself (e.g. "\<noteq>" yields
         HOL.not_equal, not the expansion's head HOL.Not) — abbreviations are
         first-class entities with their own semantics.
         Returns "" when no probe resolves — callers treat that as "not a
         resolvable notation" and fall back. Unlike `unfold_syntax`, this NEVER
         raises on an unparseable probe: each probe is guarded, because feeding a
         bare symbol is expected to fail for most templates. *)
      val resolve_notation_callback = {
        name = \<^unchecked_name>\<open>IsaMini.resolve_notation\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackString),
        ret_schema = packString,
        function = (fn (state_id, sym) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val probes =
                ["(" ^ sym ^ ")",            (* operator section, e.g. \<le> *)
                 "xPa " ^ sym ^ " yPb",      (* infix:   _ OP _ *)
                 sym ^ " xPa",               (* prefix:  OP _ *)
                 "xPa " ^ sym,               (* postfix: _ OP *)
                 sym ^ " xPa. xPa"]          (* binder:  OP x. _ *)
              fun head_const_of probe =
                \<^try>\<open>
                  (case Term.head_of (MiniLang_Agent.read_term_abbrev ctxt probe) of
                     Const (name, _) => SOME name
                   | _ => NONE)
                 catch _ => NONE\<close>
          in case get_first head_const_of probes of
               SOME name => name
             | NONE => ""
          end),
        timeout = NONE
      }

      (* Whether `const_full_name` is an abbreviation, and the head constant of
         its expansion (for the query tool's semantics fallback layer).
         Caveats, both deliberate:
         - Consts.the_abbreviation yields the NON-normalized rhs: nested
           abbreviations stay unexpanded, so exp_head may itself be an
           abbreviation. We expand only one layer, relying on abbreviation
           constants being interpreted on a par with ordinary constants.
         - The argument must be an internal (interned) full constant name —
           the callers feed names from resolve_notation / unfold_syntax /
           universal_key_of, which all satisfy this. A short name or xname
           silently yields (false, ""). *)
      val abbrev_expansion_head_callback = {
        name = \<^unchecked_name>\<open>IsaMini.abbrev_expansion_head\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackString),
        ret_schema = packPair (packBool, packString),
        function = (fn (state_id, const_name) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val consts = Proof_Context.consts_of ctxt
          in case try (Consts.the_abbreviation consts) const_name of
               SOME (_, rhs) =>
                 (true,
                  case Term.head_of (Term.strip_abs_body rhs) of
                    Const (name, _) => name
                  | _ => "")
             | NONE => (false, "")
          end),
        timeout = NONE
      }

      val schematic_vars_callback = {
        name = \<^unchecked_name>\<open>IsaMini.schematic_variables_of\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        (* (state_id, whole): whole=false → leading subgoal only;
           whole=true → the whole goal sequent. *)
        arg_schema = unpackPair (unpackString, unpackBool),
        (* (term-vars, type-vars): each a list of (display-name, type-or-sort). *)
        ret_schema = packPair (packList (packPair (packString, packString)),
                               packList (packPair (packString, packString))),
        function = (fn (state_id, whole) =>
          let val s0 = get_state state_id
              val (vars, tvars) = Minilang.schematic_vars_of_goal whole s0
              val ctxt = Minilang.context_of s0
              val string_of_type = MiniLang_Agent.string_of_type ctxt
              val string_of_sort = MiniLang_Agent.string_of_sort ctxt
           in (map (fn (name_idx, ty) =>
                     (Term.string_of_vname name_idx, string_of_type ty)) vars,
               map (fn (name_idx, srt) =>
                     (Term.string_of_vname name_idx, string_of_sort srt)) tvars)
          end handle ERROR msg => error (String.concat ["Error: ", msg])),
        timeout = NONE
      }

      (* Gate prerun: execute `opr` on the state named by `state_id` WITHOUT
         recording the result into the state table, and return, for each
         derived subgoal, its schematic term/type variables.  The reporter is
         captured (not emitted) for the duration, so the Python side sees no
         protocol messages from the prerun; derived subgoals are discriminated
         structurally by Minilang.derived_subgoals_of.  Only sound for
         operations whose dispatch path does not advance session-shared
         counters — see the contract note on Minilang.derived_subgoals_of. *)
      val schematic_vars_of_derived_subgoals_callback = {
        name = \<^unchecked_name>\<open>IsaMini.schematic_vars_of_derived_subgoals\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        (* (state_id, opr): opr in the same (cmd, arg) shape as proof_opr's. *)
        arg_schema = unpackPair (unpackString, MiniLang_Agent.xcmd_unpacker thy),
        (* per derived subgoal: (term-vars, type-vars), each a list of
           (display-name, type-or-sort) — same convention as
           IsaMini.schematic_variables_of. *)
        ret_schema = packList (packPair
          (packList (packPair (packString, packString)),
           packList (packPair (packString, packString)))),
        function = (fn (state_id, opr) =>
          breakdown_as_error \<^unchecked_name>\<open>IsaMini.schematic_vars_of_derived_subgoals\<close> (fn () =>
          let val s0 = get_state state_id
              val (s1, prerun_msgs) =
                Minilang.record_reporter (MiniLang_Agent.interpret (current_config ()) opr) s0
              val subgoals = Minilang.derived_subgoals_of s0 s1 prerun_msgs
              val ctxt = Minilang.context_of s1
              val string_of_type = MiniLang_Agent.string_of_type ctxt
              val string_of_sort = MiniLang_Agent.string_of_sort ctxt
           in map (fn g =>
                (Term.add_vars g [] |> rev |> map (fn (xi, T) =>
                   (Term.string_of_vname xi, string_of_type T)),
                 Term.add_tvars g [] |> rev |> map (fn (xi, S) =>
                   (Term.string_of_vname xi, string_of_sort S))))
              subgoals
          end) () handle Minilang.OPR_FAIL (Minilang.PROOF_FAIL, msg) =>
              error (RPC_Pretty.trim_markup msg)
            | Minilang.OPR_FAIL (Minilang.INVALID_OPR, msg) =>
              error (RPC_Pretty.trim_markup msg)
            | Minilang.OPR_FAIL (Minilang.TERMLANG, msg) =>
              error (String.concat ["Syntax Error in Term Language.\n", RPC_Pretty.trim_markup msg])
            | Minilang.OPR_FAIL (Minilang.OTHER, msg) =>
              error (RPC_Pretty.trim_markup msg)
            | MiniLang_Agent.FACT_IN_TIME_FAIL prop =>
              error (String.concat [
                "The following indicated fact is non-trivial, you must prove it manually:\n",
                RPC_Pretty.trim_markup (MiniLang_Agent.string_of_term
                  (Minilang.context_of (get_state state_id)) prop)])
            | Phi_Sledgehammer_Solver.Auto_Fail _ =>
              error "Proof operation failed."
            | ERROR msg => error (RPC_Pretty.trim_markup msg)),
        timeout = NONE
      }

      (* All free variables of the ENTIRE leading goal (premises ⟹ conclusion),
       * reverted to agent-facing names. Used by the Induction pre-flight to
       * restrict the variable-classification offer to variables that actually
       * appear in the goal, rather than every in-scope fixed variable (which
       * would include the lemma's `fixes` signature). *)
      val goal_variables_callback = {
        name = \<^unchecked_name>\<open>IsaMini.goal_variables\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackString,
        ret_schema = packList packString,
        function = (fn state_id =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              (* Free variables of the ENTIRE leading goal — premises AND
               * conclusion. Minilang's Intro moves the goal's premises out of
               * the goal term into local hypotheses, so the leading subgoal
               * term holds only the conclusion; we union the conclusion's
               * frees with the in-scope hypotheses' frees to capture
               * premise-only variables. `context_of_leading_goal` targets the
               * LEADING goal specifically (no sibling-subgoal leakage). The
               * reversion must match the context-var names exactly (Python
               * compares by string): `Variable.revert_fixed` WITHOUT
               * `Name.clean`, mirroring how `Newly_Fixed` items are reverted. *)
              val ((_, local_facts), concl) =
                Minilang.context_of_leading_goal (Minilang.print_state s0)
              val frees = fold (fn (_, t) => Term.add_frees t) local_facts
                               (Term.add_frees concl [])
           in frees
                |> map (Variable.revert_fixed ctxt o fst)
                |> distinct (op =)
          end handle ERROR msg => error (String.concat ["goal_variables: ", msg])
            | TERM (msg, _) => error (String.concat ["goal_variables: ", msg])
            | TYPE (msg, _, _) => error (String.concat ["goal_variables: ", msg])),
        timeout = NONE
      }

      val potential_defs_callback = {
        name = \<^unchecked_name>\<open>IsaMini.potential_defs_of\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackList unpackString),
        ret_schema = packList (packTuple4 (packString, packString, packString, packBool)),
        function = (fn (state_id, terms) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val SOT = MiniLang_Agent.string_of_term ctxt
              (* A candidate def is "conditional" if it carries a premise: a Pure ⟹
                 premise (Thm.nprems_of > 0) or a leading object-level ⟶ in the
                 conclusion. Unfold (Local_Defs.unfold_goals) only fires such a rule
                 when the premise is dischargeable from the goal's own premises;
                 otherwise it is a silent no-op, so the agent is warned (Python side). *)
              fun is_conditional_thm thm =
                Thm.nprems_of thm > 0 orelse
                (case Thm.concl_of thm of
                   @{const Trueprop} $ (Const (@{const_name HOL.implies}, _) $ _ $ _) => true
                 | Const (@{const_name HOL.implies}, _) $ _ $ _ => true
                 | _ => false)
              val facts = Proof_Context.facts_of ctxt
              (* Drop infrastructure / unciteable ("??.") definitions, mirroring
                 the filter applied to the semantic-search enumeration path. The
                 fact ref name may carry a "(i)" selector; strip it before the
                 name-based infra checks (the "??." extern test included). *)
              val {is_infra_thm, ...} = Infra_Filter.gen_infra_filters (Context.Proof ctxt)
              fun strip_sel s =
                case String.tokens (fn c => c = #"(") s of base :: _ => base | [] => s
              (* Terms of the leading goal — conclusion plus in-scope hypotheses
                 (Minilang's Intro moves premises out of the goal term into local
                 facts). Candidate definitions are kept only if their LHS matches
                 a subterm here. *)
              val ((_, goal_local_facts), goal_concl) =
                    Minilang.context_of_leading_goal (Minilang.print_state s0)
              val goal_terms = goal_concl :: map snd goal_local_facts
              val results = List.concat (map (fn term =>
                let val parsed_term = MiniLang_Agent.read_term ctxt term
                    val defs = Minilang.potential_defs_of ctxt (Term.head_of parsed_term) goal_terms
                 in defs
                    |> map_filter (fn (name, thm) =>
                         let val ext = Facts.extern ctxt facts name
                         in if String.isPrefix "??." ext
                               orelse is_infra_thm (strip_sel name, thm)
                            then NONE
                            else SOME (name, ext, SOT (Thm.prop_of thm), is_conditional_thm thm)
                         end)
                    (* Cap AFTER the infra / "??." filter, so the limit counts
                       citable defs (the ranking from potential_defs_of is
                       preserved by map_filter). *)
                    |> take 100
                end) terms)
              val (_, deduped) = fold (fn (q as (_, _, prop, _)) => fn (seen, acc) =>
                if member (op =) seen prop then (seen, acc)
                else (prop :: seen, acc @ [q])) results ([], [])
           in deduped
          end handle ERROR msg => error (String.concat ["Error: ", msg])
            | TERM (msg, _) => error (String.concat ["Error: ", msg])
            | TYPE (msg, _, _) => error (String.concat ["Error: ", msg])),
        timeout = NONE
      }

      val abbreviation_defs_callback = {
        name = \<^unchecked_name>\<open>IsaMini.abbreviation_defs\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackList unpackString),
        ret_schema = packList (packOption (packPair (packString, packString))),
        function = (fn (state_id, const_names) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val consts = Proof_Context.consts_of ctxt
              val ctxt' = Config.put Proof_Context.show_abbrevs false ctxt
              val SOT = MiniLang_Agent.string_of_term ctxt'
          in map (fn name =>
              (let val (T, rhs) = Consts.the_abbreviation consts name
                   val (params, body) = Term.strip_abs rhs
                   val frees = map Free params
                   val body' = Term.subst_bounds (rev frees, body)
                   val lhs = Term.list_comb (Const (name, T), frees)
               in SOME (SOT lhs, SOT body') end)
              handle TYPE _ => NONE
                   | ERROR _ => NONE
                   | TERM _ => NONE)
             const_names
          end),
        timeout = NONE
      }

      val validate_prove_in_time_callback = {
        name = \<^unchecked_name>\<open>IsaMini.validate_prove_in_time\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackList unpackString),
        ret_schema = packList (packOption packString),
        function = (fn (state_id, stmts) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
          in map (fn stmt =>
               breakdown_as_error \<^unchecked_name>\<open>IsaMini.validate_prove_in_time\<close> (fn () => \<^try>\<open>
               (* Mirror pre_resolve_fact: allow schematic vars and fix them
                  before probing, so edit-time validation matches execution. *)
               let val prop = MiniLang_Agent.read_prop_schematic ctxt stmt
                   (* Same undeclared-free guard as check_extended_fact, so the
                      edit-time prefilter rejects what execution would reject. *)
                   val _ = MiniLang_Agent.reject_undeclared_frees
                             "Prove-in-time" "fact statement" s0 [prop]
                   val (props', inner) = Variable.import_terms true [prop] ctxt
                   val goal = Goal.init (Thm.cterm_of inner (hd props'))
               in case Seq.pull (Phi_Sledgehammer_Solver.fast_mepo_tac (Time.fromSeconds 3) inner 1 goal)
                    of SOME _ => NONE
                     | NONE => SOME "Proof failed"
               end
               catch ERROR msg => SOME (RPC_Pretty.trim_markup msg)
                   | Minilang.OPR_FAIL (_, msg) => SOME (RPC_Pretty.trim_markup msg)
                   | Timeout.TIMEOUT _ => SOME "Timed out"
                   | exn => SOME (RPC_Pretty.trim_markup (Runtime.exn_message exn))\<close>) ()
               handle ERROR msg => SOME msg   (*a breakdown's alone: the others are caught above*)
            ) stmts
          end),
        timeout = NONE
      }

      val thm_cache = Universal_Key.new_thm_uk_cache ()

      val contextual_thms_callback = {
        name = \<^unchecked_name>\<open>IsaMini.contextual_thms\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackString,
        ret_schema = packList (packPair (Universal_Key.pack_universal_key, packString)),
        function = contextual_thms thm_cache NONE o get_state,
        timeout = NONE
      }

      val filtered_contextual_thms_callback = {
        name = \<^unchecked_name>\<open>IsaMini.filtered_contextual_thms\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackTuple5
          (unpackList unpackString, unpackList unpackString, unpackList unpackString,
           unpackList unpackString, unpackList unpackString)),
        ret_schema = #ret_schema contextual_thms_callback,
        function = (fn (state_id, filters) =>
          contextual_thms thm_cache (SOME filters) (get_state state_id)),
        timeout = NONE
      }

      val fact_propositions_callback = {
        name = \<^unchecked_name>\<open>IsaMini.fact_propositions\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString, unpackList unpackString),
        ret_schema = packList (packPair (packString, packString)),
        function = (fn (state_id, names) =>
          let val ctxt = Minilang.context_of (get_state state_id)
              val SOT  = MiniLang_Agent.string_of_term ctxt
          in map_filter (fn nm =>
               case the_default [] (try (MiniLang_Agent.read_thms ctxt) nm) of
                   [] => NONE
                 | th :: _ => SOME (nm, SOT (Thm.prop_of th))) names
          end),
        timeout = NONE
      }

      (* Rank the proof's used facts in the worker's own context. The state
         can contain later siblings beyond the worker's goal_count. *)
      val mepo_used_facts_callback = {
        name = \<^unchecked_name>\<open>IsaMini.mepo_used_facts\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackTuple5 (unpackString, unpackList unpackString,
          unpackList unpackString, unpackInt, unpackInt),
        ret_schema = packList packString,
        function = (fn (state_id, names, exclude, max_facts, goal_count) =>
          if max_facts <= 0 orelse goal_count <= 0 orelse null names then []
          else
            let
              val state = get_state state_id
              val ctxt = Minilang.context_of state
              val thy = Proof_Context.theory_of ctxt
              val facts = Proof_Context.facts_of ctxt

              (* Use the same namespace as retrieve_entity. Split groups
                 before ranking so selecting one member costs one slot. *)
              fun resolve name =
                let
                  val (base, index) = Theory_Structure.parse_thm_name name
                  val full = Facts.intern facts base
                in
                  if Long_Name.is_hidden (Facts.extern ctxt facts full) then []
                  else
                    (case Facts.lookup (Context.Proof ctxt) facts full of
                      NONE => []
                    | SOME {thms, ...} =>
                        (case index of
                          NONE => Thm_Name.make_list (full, thms)
                        | SOME i =>
                            if i >= 1 andalso i <= length thms andalso
                               name = Thm_Name.print (base, i)
                            then [((full, i), nth thms (i - 1))]
                            else []))
                end
              val lookup = the_default [] o try resolve

              fun strip goal =
                let
                  val st = Goal.init (Thm.cterm_of ctxt goal)
                  val (_, hyps, concl) = ATP_Util.strip_subgoal st 1 ctxt
                in (hyps, concl) end
              val goals =
                (case Minilang.leading_goal_data state of
                  (NONE, _) => []
                | (SOME _, _) =>
                    Minilang.leading_proof_sequent_of state
                    |> Minilang.goals_of' |> take goal_count |> map strip)
              val premises = maps fst goals @ map snd (Minilang.get_local_facts state) @
                map Thm.term_of (Assumption.all_assms_of ctxt)
              val shown = fold (Termset.insert o Thm.prop_of o snd)
                (maps lookup exclude) (Termset.make premises)
              fun add (name, th) (seen, acc) =
                let val prop = Thm.prop_of th in
                  if Termset.member seen prop then (seen, acc)
                  else (Termset.insert prop seen, (Thm_Name.print name, th) :: acc)
                end
              val candidates = fold add (maps lookup names) (shown, []) |> snd |> rev
              val stature = (ATP_Problem_Generate.Global, ATP_Problem_Generate.General)
              fun lazy_fact (name, th) = ((K name, stature), th)
            in
              if null goals orelse null candidates then []
              else
                Sledgehammer_MePo.mepo_suggested_facts ctxt
                  (Sledgehammer_Commands.default_params thy []) max_facts NONE
                  premises (Logic.mk_conjunction_balanced (map snd goals))
                  (map lazy_fact candidates)
                |> map (fst o fst)
                |> filter (AList.defined (op =) candidates)
                |> take max_facts
            end),
        timeout = NONE
      }

      val check_looping_rules_callback = {
        name = \<^unchecked_name>\<open>IsaMini.check_looping_rules\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackTuple4 (
          unpackString,            (* state_id *)
          unpackList unpackString, (* fact_names *)
          unpackBool,              (* simplify_goal *)
          unpackList unpackString  (* premise_names *)
        ),
        ret_schema = packList (packTuple3 (
          packInt,                                                       (* fact index *)
          packString,                                                    (* rule pretty-print *)
          packList (packPair (packString, MiniLang_Agent.pack_raw_term)) (* (pretty, raw_term) *)
        )),
        function = check_looping_rules get_state,
        timeout = NONE
      }

      (* Shared result packer + formatter for the analyze_* callbacks.
       * Return shape: Option<(rule_name_opt, consumes, consume_premises,
       *                      remaining_premises, schematic_vars)>.
       * `consume_premises` / `remaining_premises` are pretty-printed;
       * `schematic_vars` is the list of (varname, type) pairs appearing
       * inside consume_premises (the vars the user must either instantiate
       * or discharge via `using`). *)
      (* Return shape: a TRIPLE <dirty_var_names, relevant_facts, analysis>.
       * `dirty_var_names` = the variables a relevant fact may mention (the
       * induction target's frees ∪ `arbitrary`); shown in the picker prompt.
       * `relevant_facts` (the named local facts mentioning those vars; empty
       * for case-split) and `dirty_var_names` are carried OUTSIDE the analysis
       * option, so they are delivered even when no named rule is picked
       * (`analyze_*` returns NONE) — the common case for default structural
       * inductions. `analysis` keeps its original 5-tuple-option shape
       * (rule_name, consumes, consume_prems, remaining_prems, schematic_vars). *)
      val analyze_ret_schema =
        packTuple3 (
          packList packString,
          packList (packPair (packString, packString)),
          packOption (packTuple5 (
            packOption packString,
            packInt,
            packList packString,
            packList packString,
            packList (packPair (packString, packString)))))
      fun format_analysis ctxt (opt : Minilang.induct_analysis option) =
        case opt of
          NONE => NONE
        | SOME {rule_name, consumes, consume_premises, remaining_premises, ...} =>
            let val sot = MiniLang_Agent.string_of_term ctxt
                val sotyp = MiniLang_Agent.string_of_type ctxt
                val schematic_vars =
                  fold Term.add_vars consume_premises []
                  |> distinct (op =)
                  |> map (fn (name_idx, ty) =>
                          (Term.string_of_vname name_idx, sotyp ty))
            in SOME (rule_name, consumes,
                     map sot consume_premises,
                     map sot remaining_premises,
                     schematic_vars) end
      fun analyze_error callback_name msg =
        error (String.concat [callback_name, ": ", msg])

      (* Pre-flight analysis for INDUCT. *)
      val analyze_induct_callback = {
        name = \<^unchecked_name>\<open>IsaMini.analyze_induct\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackTuple5 (
          unpackString,                                 (* state_id *)
          unpackString,                                 (* target term *)
          unpackList (unpackOption unpackString),       (* vars (opt_var_names) *)
          unpackList unpackString,                      (* arbitrary (term strings, expected Free) *)
          unpackOption unpackString                     (* rule source *)
        ),
        ret_schema = analyze_ret_schema,
        function = (fn (state_id, target, _, arbitrary, rule_src_opt) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val sot = MiniLang_Agent.string_of_term ctxt
              val target_term = MiniLang_Agent.read_term ctxt target
              val arbitrary_terms = map (MiniLang_Agent.read_term ctxt) arbitrary
              val arbitrary_vs = map (fn Free nt => nt
                                       | x => error ("The `arbitrary` argument must be variables, \
                                                     \but (" ^ sot x ^ ") is given.")) arbitrary_terms
              val opt_rule = Option.map
                 (single o MiniLang_Agent.read_single_rule ctxt) rule_src_opt
              (* Candidate IH facts: in-scope local facts whose proposition
               * mentions the induction target ∪ `arbitrary` vars. Read straight
               * from the leading goal's `local_facts`, which already carries one
               * (name, prop) entry per theorem with the standard indexed name
               * (`h`, or `h(1)`/`h(2)` for a multi-thm fact — see
               * Minilang_Aux.flatten_facts). So every DIRTY theorem of a
               * multi-thm fact is surfaced under its own selectable, 1-based
               * `h(i)` name, which the carry-through (retrieve_entity /
               * Attrib.eval_thms) resolves. *)
              val dirty_frees = Term.add_frees target_term arbitrary_vs
              val dirty = member (op =) dirty_frees
              val ((_, local_facts), _) =
                Minilang.context_of_leading_goal (Minilang.print_state s0)
              (* Keep only the INNERMOST binding for each name: a name shared
               * across nested scopes resolves (in the carry-through, via
               * Facts.lookup) to the innermost one. `context_of_leading_goal`
               * lists outer→inner, so `fold_rev` (right-to-left) keeps the
               * rightmost (innermost) occurrence while rebuilding left-to-right
               * display order. *)
              val dedup_facts =
                fold_rev (fn (n, t) => fn acc =>
                            if AList.defined (op =) acc n then acc
                            else (n, t) :: acc)
                         local_facts []
              val relevant_facts =
                dedup_facts
                |> filter (fn (_, t) =>
                     Term.exists_subterm (fn Free f => dirty f | _ => false) t)
                |> map (fn (name, t) => (name, sot t))
              (* Revert internal fixed-var names (`n__`) to the agent-facing
               * names (`n`) for the picker prompt. *)
              val dirty_var_names =
                dirty_frees |> map (Variable.revert_fixed ctxt o fst)
                            |> distinct (op =)
          in (dirty_var_names, relevant_facts,
              format_analysis ctxt (Minilang.analyze_induct s0 target_term opt_rule))
          end handle ERROR msg => analyze_error "analyze_induct" msg
                   | TERM (msg, _) => analyze_error "analyze_induct" msg
                   | TYPE (msg, _, _) => analyze_error "analyze_induct" msg),
        timeout = NONE
      }

      (* Pre-flight analysis for CASE_SPLIT. Mirrors analyze_induct but with
       * no `arbitrary` argument and a single-thm rule. *)
      val analyze_case_split_callback = {
        name = \<^unchecked_name>\<open>IsaMini.analyze_case_split\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackTuple4 (
          unpackString, unpackString,
          unpackList (unpackOption unpackString),
          unpackOption unpackString
        ),
        ret_schema = analyze_ret_schema,
        function = (fn (state_id, target, _, rule_src_opt) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
              val target_term = MiniLang_Agent.read_term ctxt target
              val opt_rule = Option.map (MiniLang_Agent.read_single_rule ctxt) rule_src_opt
          in ([], [], format_analysis ctxt (Minilang.analyze_case_split s0 target_term opt_rule))
          end handle ERROR msg => analyze_error "analyze_case_split" msg
                   | TERM (msg, _) => analyze_error "analyze_case_split" msg
                   | TYPE (msg, _, _) => analyze_error "analyze_case_split" msg),
        timeout = NONE
      }

      (* Pre-flight validation for schematic-variable instantiation of an
       * induction / case-split rule. Read the final source exactly as in
       * check_command. Older clients supply separate instantiations. *)
      val validate_instantiation_callback = {
        name = \<^unchecked_name>\<open>IsaMini.validate_instantiation\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackTuple3 (
          unpackString,                                 (* state_id *)
          unpackString,                                 (* rule source *)
          unpackList (unpackPair (unpackString, unpackString)) (* (var, term) instantiations *)
        ),
        ret_schema = packOption packString,
        function = (fn (state_id, rule_src, insts) =>
          let val s0 = get_state state_id
              val ctxt = Minilang.context_of s0
                         |> Config.put show_sorts true
              fun validate () =
                let val rule = MiniLang_Agent.read_single_rule ctxt rule_src
                    fun inst (v, t) = ((Minilang_Aux.parse_var v, Position.none), t)
                in if null insts then NONE
                   else (Rule_Insts.where_rule ctxt (map inst insts) [] rule; NONE)
                end
          in \<^try>\<open>validate ()
               catch ERROR msg => SOME (RPC_Pretty.trim_markup msg)
                   | exn => SOME (RPC_Pretty.trim_markup (Runtime.exn_message exn))\<close>
          end),
        timeout = NONE
      }

      (* Pre-flight validation for instantiating residual schematic
       * variables in the WHOLE goal AFTER a rule/case-split/induction has
       * been applied. Takes one round of (var-name, value-string) pairs and
       * applies it to the current (post-rule) goal state via the same
       * 2-phase primitive used on replay. Returns NONE on success, or
       * SOME error_msg on any failure (malformed name, unknown/non-goal
       * variable, type/sort clash) — turned into a clean BadAnswer on the
       * Python side. *)
      val validate_inst_var_callback = {
        name = \<^unchecked_name>\<open>IsaMini.validate_inst_var\<close>,
        on_interrupt = Remote_Procedure_Calling.Reraise,
        arg_schema = unpackPair (unpackString,
                       unpackList (unpackPair (unpackString, unpackString))),
        ret_schema = packOption packString,
        function = (fn (state_id, round) =>
          let val s0 = get_state state_id
          in \<^try>\<open>(MiniLang_Agent.apply_post_insts [round] s0; NONE)
               catch ERROR msg => SOME (RPC_Pretty.trim_markup msg)
                   | exn => SOME (RPC_Pretty.trim_markup (Runtime.exn_message exn))\<close>
          end),
        timeout = NONE
      }

      (* Build AoA command with local callbacks.  No hashing and no store access
         in here (D59): the key lives in the caching layer (run_AoA /
         hammer_or_AoA), computed on the goal BEFORE preprocessing. *)
      val s0_flat_goal = flat_goal_of s0
      val au = agent_context_unpacker
      (* K false: the method name space contributes no retrieval candidate in an
         AoA call: the candidates are the tactic whitelist's entries (Python,
         docs/TACTIC_DESIGN.md), never the store's enumeration (which keeps
         every method outside Main). *)
      val entity_callbacks = Semantic_Store.make_entity_callbacks (Context.Proof ctxt) (K false) au
      (* Keep the ten stats slots below compatible with older Python hosts.
         Requests, retries, responses and usage records are unknown until reported. *)
      val request_counts = Unsynchronized.ref (~1, ~1, ~1, ~1)
      val framework_callbacks = [
          mk_callback {
            name = \<^unchecked_name>\<open>IsaMini.request_counts\<close>,
            on_interrupt = Remote_Procedure_Calling.Reraise,
            arg_schema = unpackTuple4 (unpackInt, unpackInt, unpackInt, unpackInt),
            ret_schema = packUnit,
            function = (fn counts => request_counts := counts),
            timeout = NONE
          },
          mk_callback proof_opr_callback,
          mk_callback reset_state_callback,
          mk_callback set_replay_mode_callback,
          mk_callback lookup_fact_callback,
          make_retrieve_entity_callback (fn _ => thm_roles) au,
          mk_callback compute_bindings_callback,
          mk_callback decide_auto_intro_callback,
          mk_callback check_term_callback,
          mk_callback induction_target_hits_binder_callback,
          mk_callback unfold_syntax_callback,
          mk_callback resolve_notation_callback,
          mk_callback abbrev_expansion_head_callback,
          mk_callback schematic_vars_callback,
          mk_callback schematic_vars_of_derived_subgoals_callback,
          mk_callback goal_variables_callback,
          mk_callback potential_defs_callback,
          mk_callback abbreviation_defs_callback,
          mk_callback analyze_induct_callback,
          mk_callback analyze_case_split_callback,
          mk_callback validate_instantiation_callback,
          mk_callback validate_inst_var_callback,
          mk_callback contextual_thms_callback,
          mk_callback filtered_contextual_thms_callback,
          mk_callback fact_propositions_callback,
          mk_callback mepo_used_facts_callback,
          mk_callback validate_prove_in_time_callback,
          mk_callback check_looping_rules_callback,
          Universal_Key.make_universal_key_callback' (SOME thm_cache) au,
          Universal_Key.make_key_of_theorems_callback' (SOME thm_cache) au,
          Config.make_config_lookup_callback au] @
        entity_callbacks @ [
          Context_Callbacks.make_theory_long_name_callback au,
          Context_Callbacks.make_experience_constituents_callback au,
          Context_Callbacks.make_experiences_callback au,
          Context_Callbacks.make_declared_digest_callback au,
          Context_Callbacks.make_declared_keys_callback au,
          Context_Callbacks.make_declared_records_callback au,
          Context_Callbacks.make_loaded_theory_hashes_callback au,
          Semantic_Store.make_interpret_theory_callback au
        ]

      (* The active operations' callbacks (docs/USER_OPERATIONS.md, section 5.2),
         after AoA's own: a name AoA, a global callback or another user
         operation holds is refused. *)
      val env : MiniLang_Agent_Plugin.env =
        {state_of = fn id => Symtab.lookup (!state) id, config = current_config}
      val user_callbacks = maps (fn reg => #callbacks (#operation reg) env) active_operations
      val _ = fold (fn (cb : callback') => fn taken =>
                if member (op =) taken (#name cb)
                   orelse is_some (Remote_Procedure_Calling.get_global_callback (#name cb))
                then error ("Callback " ^ quote (#name cb) ^ " of a user operation: the name is already taken")
                else #name cb :: taken)
              user_callbacks (map #name framework_callbacks)

      val aoa_cmd = {
        name = \<^unchecked_name>\<open>IsaMini.AoA\<close>,
        arg_schema = (fn (global_context, driver, invocation_id) =>
            let val log_dir = Config.get ctxt AoA_log_dir
                val retrieval_forking = Config.get ctxt AoA_retrieval_forking
                val interactive_retrieval = Config.get ctxt AoA_interactive_retrieval
                val (_, budget) = cfg
                val enable_write_memory = Config.get ctxt AoA_enable_write_memory
                val enable_read_memory = Config.get ctxt AoA_enable_read_memory
                val enable_locale = Config.get ctxt AoA_enable_locale
                val auto_use_concept =
                  Config.get ctxt AoA_auto_use_concept andalso
                  is_some (Minilang_Concept_Hooks.package ctxt)
                (* the whitelist, in whitelist order: (agent-visible name, full
                   name, interpretation, in_prompt, universal key); the six
                   switches share a slot, packTuple12 being mlmsgpack's widest *)
                fun pack_tactic {name, full, interpretation, in_prompt, key} =
                  packTuple5 (packString, packString, packString, packBool,
                              Universal_Key.pack_universal_key)
                             (name, full, interpretation, in_prompt, key)
            in packTuple12 (context_packer ctxt, minilang_flat_goal_packer ctxt,
                           packString, packString, packString, packString, packString,
                           packTuple3 (packInt, packInt, packInt),
                           packPair (packString, I),
                           packTuple6 (packBool, packBool, packBool, packBool, packBool, packBool),
                           packList packString,
                           packList pack_tactic)
                          (global_context, s0_flat_goal, driver, log_dir, invocation_id,
                           retrieval_forking, interactive_retrieval,
                           (#timeout_seconds budget, #max_tool_calls budget, #max_retries budget),
                           (#name task, #payload task),
                           (enable_write_memory, enable_read_memory, enable_locale, auto_use_concept,
                            generation_enabled ctxt AoA_gen_thought "AoA_GEN_THOUGHT",
                            generation_enabled ctxt AoA_gen_english "AoA_GEN_ENGLISH"),
                           map (#name o #operation) active_operations,
                           tactics_of ctxt)
            end),
        (* Stats tuple: the 10th element is assembled_isabelle_time as
           (cpu_ms, wall_ms) (D61) — the per-op ML execution times summed over
           the assembly verification replay of the final op stream.  It is NOT
           part of agent_cost; raw_AoA folds it into the replay-time by-product
           right below.  No blob comes back over this wire: raw_AoA assembles
           the blob itself from the returned op stream (D41 — the blob never
           leaves ML: the blob codec, encode_blob and decode_blob). *)
        ret_schema = unpackTuple5 (unpackList (MiniLang_Agent.xcmd_unpacker thy),
                                   unpackOption unpackString,
                                   (fn src => let val ((i,cw,cr,o_,c,tc,it,mt,qwt,ait), src') =
                                      unpackTuple10 (unpackInt,unpackInt,unpackInt,unpackInt,unpackReal,unpackInt,unpackReal,unpackReal,unpackReal,
                                                     unpackPair (unpackInt, unpackInt)) src
                                    in (({input=i,cache_write=cw,cache_read=cr,output=o_,cost=c,tool_calls=tc,isabelle_time=it,model_time=mt,quota_wait_time=qwt}, ait), src') end),
                                   unpackOption unpackString,
                                   unpackOption unpackString),
        timeout = NONE,
        callback = framework_callbacks @ user_callbacks
      }

      val timer = Timer.startRealTimer ()
      val (xcmds, s1o,
           ({input, cache_write, cache_read, output, cost, tool_calls, isabelle_time, model_time, quota_wait_time},
            assembled_isabelle_time_ms),
           reason, detail) =
            call_command aoa_cmd (global_context, driver, invocation_id)
      val elapsed = Timer.checkRealTimer timer
      val agent_cost : agent_cost =
        {input=input, cache_write=cache_write, cache_read=cache_read, output=output,
         cost=cost, tool_calls=tool_calls, isabelle_time=isabelle_time, model_time=model_time,
         quota_wait_time=quota_wait_time, request_counts= !request_counts}
      (* tracing, per the §6.2 channel table (round-3 review PC-2, author ruling a) *)
      val _ = tracing (string_of_cost agent_cost ^ " time=" ^ Time.toString elapsed ^ "s")
   in case s1o
   of SOME s1 => (
   case Symtab.lookup (!state) s1
   of SOME s1' =>
        if Minilang.is_finished s1'
        then let
          in if exists (fn MiniLang_Agent.SORRY_NEXT _ => true
                         | MiniLang_Agent.SORRY_END_ALL _ => true
                         | MiniLang_Agent.SORRY_ONLY => true
                         | _ => false) xcmds
           then error "Internal Error: the returned proofs contains axiomatic sorry."
           else ()
           ; let (* D41: raw_AoA itself assembles the blob with the blob codec —
                    the split script never left this function, and Python
                    already handed the final op stream back in the return
                    value. *)
                 val prf_text = "aoa_replay " ^ quote (encode_blob thy (split_script, xcmds))
                 (* D61: what a REPLAY of this proof will cost — entry
                    preprocessing plus the final op stream's summed ML time
                    (measured over the assembly verification replay).  LLM
                    round-trips, RPC overhead and dead branches are deliberately
                    not in it.  Raw (undivided) times: the write layer divides
                    by Timeout.scale. *)
                 val replay_time =
                   Phi_Proof_Store.add_times prep_time
                     (Phi_Proof_Store.times_of_ms assembled_isabelle_time_ms)
              in ((xcmds, agent_cost, replay_time, prf_text),
                  Minilang.conclude ctxt s1'
                  |> restore_concl orig_concl (*verbatim conclusion, stage 4e*))
             end
         end
        else error "Internal Error: the proof state returned by the Agent is not finished"
    | NONE => error "Internal Error: the state returned by the Agent is not found"
  ) | NONE =>
        (case reason
          of SOME r => raise Agent_Give_Up (r, the_default "" detail, agent_cost)
           | NONE => error "Agent gives up (protocol error: missing reason)")
  end

(*** run_AoA — the caching wrapper: [read_store -> level-0 lookup, whose
     by-hash promotion and L1 upgrade are gated by write_store] -> raw_AoA ->
     [write_store -> write-back].  No gate here (it sits in raw_AoA's
     entry). ***)

fun run_AoA {driver, minilang_cfg, budget, invocation_id,
             read_store, write_store, async_mode, task, user_operations} (ctxt, sequent) =
  let val read  = case read_store  of SOME b => b | NONE => Config.get ctxt AoA_read_proof_store
      val write = case write_store of SOME b => b | NONE => Config.get ctxt AoA_write_proof_store
      (* One call, one key (D59): the all-goals key of the ORIGINAL,
         pre-preprocessing goal — the split race must not move the key. *)
      val hash = Hasher.all_goals (ctxt, sequent)
      val key = Hasher.hex hash
   in case (if read
            then Proof_Store_AoA.store_hit_replay {key = key, hash = SOME hash, write_store = write}
                                                  (ctxt, sequent)
            else NONE) of
        SOME (std_time, prf_text, sequent') =>
          (* Level-0 hit: the agent never ran — [] and zero_cost are statements
             of fact, not placeholders (§2.3).  The recorded standard-machine
             times are scaled back to this machine's clock; the stored text goes
             out verbatim (the blob never leaves ML: the blob codec, encode_blob
             and decode_blob). *)
          (Future.value ([], zero_cost, Phi_Proof_Store.machine_time std_time, prf_text),
           sequent')
      | NONE =>
          let val (_, futs, sequent') =
                Phi_Sledgehammer_Solver.async_prove async_mode
                  Phi_Sledgehammer_Solver.All_At_Once
                  (raw_AoA {driver = driver, minilang_cfg = minilang_cfg, budget = budget,
                            invocation_id = invocation_id, task = task,
                            user_operations = user_operations})
                  (ctxt, sequent)
           in case futs of
                [fut] =>
                  let (* The write-back rides as a DEPENDENT task on the product
                        future (§2.5): the sync state joins a fulfilled
                        Future.value, the async state wakes after the fork —
                        one piece of code for both.  This join is the
                        sanctioned store-write exception to the no-join rule.
                        interrupts = true (stage-0 ruling on store-write forks):
                        forked uninterruptible, the timeout-less L1 RPC
                        (Proof_Store_AoA.l1_write) could never be cancelled. *)
                      val _ =
                        if write then
                          ignore ((singleton o Future.forks)
                            {name = "run_AoA_store_write", group = NONE,
                             deps = [Future.task_of fut], pri = ~1, interrupts = true}
                            (fn () =>
                               case Exn.capture Future.join fut of
                                 Exn.Res (_, _, replay_time, prf_text) =>
                                   let val thy = Proof_Context.theory_of ctxt
                                       val std = Phi_Proof_Store.standard_time replay_time
                                    in Phi_Proof_Store.update_cached_proof thy {id = key, hash = SOME hash, rewrites = false} (std, prf_text)
                                     ; Proof_Store_AoA.l1_write (key, std, prf_text)
                                   end
                               | Exn.Exn _ => () (*no proof came out: nothing to write*)))
                        else ()
                   in (fut, sequent') end
              | _ =>
                  (* async_prove's zero-subgoal short circuit: nothing to prove,
                     nothing ran, nothing is written. *)
                  (Future.value ([], zero_cost, Phi_Proof_Store.zero_times, ""), sequent')
          end
  end


(*** aoa_replay — the replay of a blob decode_blob reads (§2.7).  The
     method itself is registered in Minilang_AoA.thy (D39); this is its body.
     Failure is METHOD failure (an empty result sequence), so eval_prf_str's
     caller reads it as "cached proof no longer works". ***)

(* Execute the recorded split script (D41): a method text applied to the whole
   state — replaces the recording-side race, never re-runs it. *)
fun exec_split_script ctxt script st =
  let val seq =
        Method.evaluate_runtime (MiniLang_Agent.read_method_text ctxt script) ctxt [] (ctxt, st)
   in case Position.setmp_thread_data Position.none Seq.pull seq of
        SOME (Seq.Result (_, st'), _) => st'
      | _ => error ("aoa_replay: the recorded split script failed: " ^ script)
  end

fun is_dummy th =
  let fun chk (Const(\<^const_name>\<open>Pure.term\<close>, _) $ _) = true
        | chk (Const(\<^const_name>\<open>Pure.prop\<close>, _) $ X) = chk X
        | chk _ = false
   in Thm.is_dummy th orelse chk (Thm.prop_of th)
  end

fun aoa_replay_method b64 _ (*using*) (ctxt, sequent) = Seq.make (fn () =>
  (* The dummy guard all three methods share.  Isar's method machinery has a
     closure phase that evaluates the method once on a premise-less dummy
     state; without this guard the pipeline below crashes on that dummy
     (major_prem_of: rule with no premises), the whole replay is reported
     failed, and the REAL state is never tried — which tombstones a healthy
     store record (the D29 breaker caught by stage 5's first live replay). *)
  if is_dummy sequent then NONE else \<^try>\<open>
  let (* 0: decode the blob (D30) *)
      val (script, ops) = decode_blob (Proof_Context.theory_of ctxt) b64
      (* Same verbatim-conclusion contract as raw_AoA (stage 4e): replay and
         live are symmetric consumers of the round trip below. *)
      val orig_concl = Drule.strip_imp_concl (Thm.cprop_of sequent)
      (* 1-3: replay order mirrors the recording order (D64): deterministic
         segments re-run in place, the split segment runs the recorded script. *)
      val st1 = standard_tac_segment ctxt sequent
      val st2 = if script = "" then st1 else exec_split_script ctxt script st1
      val st3 = merge_segment ctxt st2
      (* 4-6 *)
      val ctxt' = configure_for_minilang ctxt
      val s0 = Minilang.INIT ctxt' st3
      val counters = {prem_counter = Synchronized.var "prem_counter" 0}
                       : MiniLang_Agent.counters
      val _ = Minilang.set_reporter (K ())
      val (dcfg, dbudget) = MiniLang_Agent.default_cfg
      val config = (dcfg, dbudget, counters, MiniLang_Agent.REPLAY)
                     : MiniLang_Agent.config
      (*record point (EVENT_LOG_PLAN 7): a breakdown escaping a replayed op is
        attributed to the failing step; record_breakdown is a no-op otherwise*)
      val step = Unsynchronized.ref 0
      fun interpret1 cmd s =
        (step := !step + 1;
         case Exn.capture (MiniLang_Agent.interpret config cmd) s of
           Exn.Res s' => s'
         | Exn.Exn exn =>
           (Exception_Log.record_breakdown
              ("aoa_replay step " ^ string_of_int (!step) ^ "/" ^ string_of_int (length ops) ^
               " op=" ^ (case cmd of MiniLang_Agent.HAMMER _ => "HAMMER"
                                   | MiniLang_Agent.HAVE _ => "HAVE"
                                   | MiniLang_Agent.INTRO _ => "INTRO"
                                   | MiniLang_Agent.WITNESS _ => "WITNESS"
                                   | _ => "other")) exn;
            Exn.reraise exn))
      val s1 = fold interpret1 ops s0
      (* 7 *)
      val th = Minilang.conclude ctxt' s1
               |> restore_concl orig_concl
   in SOME (Seq.Result (ctxt, th), Seq.empty) end
  catch exn =>
    (tracing ("[aoa_replay] replay failed: " ^ Runtime.exn_message exn); NONE)\<close>)


(*** The tactic ***)

(*** hammer_or_AoA — the phi ↔ AoA facade (§2.3): [read_store -> level-0
     three-level lookup] -> ONE fork [ all_auto ORELSE run_AoA ] -> write-back
     at the fork's end.  The fork wraps STRICTLY the MISS path; every lookup
     and hit-replay is synchronous, outside the fork.  hammer_or_AoA did the
     read, so hammer_or_AoA does the (one) write: both inner branches are
     constant read_store = write_store = SOME false and only produce proofs. ***)

fun hammer_or_AoA' {fact_override, proof_id, hammer_timeout, async_mode,
                    read_store, write_store, task, user_operations} ctxt sequent =
  let val read  = case read_store  of SOME b => b | NONE => Config.get ctxt AoA_read_proof_store
      val write = case write_store of SOME b => b | NONE => Config.get ctxt AoA_write_proof_store
      (* One call, one key (§2.3): a given id verbatim, else the all-goals key
         of the ORIGINAL goal — the same formula run_AoA uses.  The hash is
         the second key of the same record; it is only computed when the
         store is touched at all. *)
      val (key, hash) =
        case proof_id of
          SOME id => (id, if read orelse write then SOME (Hasher.all_goals (ctxt, sequent)) else NONE)
        | NONE => let val h = Hasher.all_goals (ctxt, sequent) in (Hasher.hex h, SOME h) end
   in case (if read
            then Proof_Store_AoA.store_hit_replay {key = key, hash = hash, write_store = write}
                                                  (ctxt, sequent)
            else NONE) of
        SOME (std_time, prf_text, sequent') =>
          (* Level-0 hit: the stored record goes out verbatim.  A hit by id wrote
             nothing; a hit by goal hash was promoted under `key`, and an L1 hit
             was upgraded into L2 -- both inside store_hit_replay, both gated by
             the same write_store. *)
          (Future.value (std_time, prf_text), sequent')
      | NONE =>
          let (* The MISS path, run once inside the (single) fork: engine
                 first, AoA on Auto_Fail.  Both branches yield the same shape
                 — (raw un-divided time, proof text) — so the write-back below
                 is written once (§7 stage 4 step 4).  The two Future.joins
                 in here are NOT main-path joins: both inner calls are
                 constant async_mode = Sync, so the joined futures are
                 fulfilled Future.values (the same class as the two sanctioned
                 sync call sites on §2.5's whitelist — flagged for the
                 whitelist's next revision). *)
              fun by_agent (ctxt, sequent) =
                let val driver = Config.get ctxt aoa_driver
                    val invocation_id = make_invocation_id ()
                    val log_dir = Config.get ctxt AoA_log_dir
                    val _ = tracing ("AoA (driver: " ^ driver ^ ", logs: "
                              ^ (if log_dir = "" then "(no logging)"
                                 else log_dir ^ "/" ^ invocation_id) ^ ")")
                    val (agent_cfg, budget) = MiniLang_Agent.default_cfg
                    val (fut, sequent') =
                      run_AoA {driver = driver, minilang_cfg = agent_cfg,
                               budget = budget, invocation_id = invocation_id,
                               read_store = SOME false, write_store = SOME false,
                               async_mode = Phi_Sledgehammer_Solver.Sync,
                               task = task, user_operations = user_operations} (ctxt, sequent)
                    (* run_AoA's third and fourth by-products: what a replay
                       will spend (raw, un-divided) and the assembled
                       `aoa_replay "<b64>"` text — the same shape the engine
                       branch hands back. *)
                    val (_, _, replay_time, prf_text) = Future.join fut
                 in ((replay_time, prf_text), sequent') end
              fun miss_path (ctxt, sequent) =
                (* A test driver's case IS the agent — scripted, no language model
                   behind it — so the engine is skipped: it would take the
                   fixture's goal before the case ran.  The bare "test" driver
                   names no case and keeps the engine (names_test_case). *)
                if names_test_case (Config.get ctxt aoa_driver) then by_agent (ctxt, sequent)
                else
                  (let val (tp_fut, sequent') =
                         Phi_Sledgehammer_Solver.all_auto
                           (*Sync is load-bearing twice over: the handler below has
                             to SEE the Auto_Fail to fall back to AoA, and this whole
                             function is already the body of the one fork.*)
                           {improved = true, async_mode = Phi_Sledgehammer_Solver.Sync,
                            fact_override = fact_override, proof_id = SOME key,
                            timeout = hammer_timeout,
                            read_store = SOME false, write_store = SOME false} ctxt sequent
                    in (Future.join tp_fut, sequent') end
                   (* §2.9's consumption rule: Internal_Failure means the ENGINE
                      is broken, not that the goal is hard — it goes straight up
                      with its payload.  Falling back to AoA here would burn an
                      LLM call per obligation and, with the gate closed, replace
                      the real diagnostic (say, a typo in
                      auto_sledgehammer_params) with the gate's message. *)
                   handle e as Phi_Sledgehammer_Solver.Auto_Fail
                                 (Phi_Sledgehammer_Solver.Internal_Failure _) =>
                            Exn.reraise e
                        | Phi_Sledgehammer_Solver.Auto_Fail _ => by_agent (ctxt, sequent))
              val (_, futs, sequent') =
                Phi_Sledgehammer_Solver.async_prove async_mode
                  Phi_Sledgehammer_Solver.All_At_Once miss_path (ctxt, sequent)
           in case futs of
                [fut] =>
                  let (* The write-back rides as a DEPENDENT task on the
                        product future (§2.5) — sync joins a fulfilled value,
                        async wakes after the fork; one piece of code for
                        both.  This join is the sanctioned store-write
                        exception to the no-join rule.  interrupts = true
                        (stage-0 ruling): forked uninterruptible, the
                        timeout-less L1 RPC (Proof_Store_AoA.l1_write) could
                        never be cancelled. *)
                      val _ =
                        if write then
                          ignore ((singleton o Future.forks)
                            {name = "hammer_or_AoA_store_write", group = NONE,
                             deps = [Future.task_of fut], pri = ~1, interrupts = true}
                            (fn () =>
                               case Exn.capture Future.join fut of
                                 Exn.Res (time, prf_text) =>
                                   let val thy = Proof_Context.theory_of ctxt
                                       val std = Phi_Proof_Store.standard_time time
                                    in Phi_Proof_Store.update_cached_proof thy {id = key, hash = hash, rewrites = false} (std, prf_text)
                                     ; Proof_Store_AoA.l1_write (key, std, prf_text)
                                   end
                               | Exn.Exn _ => () (*no proof came out: nothing to write*)))
                        else ()
                   in (Future.map (fn (time, text) => (Phi_Proof_Store.standard_time time, text)) fut,
                       sequent')
                  end
              | _ =>
                  (* async_prove's zero-subgoal short circuit: nothing to
                     prove, nothing ran; the product is "-", the method that
                     does nothing, as auto and all_auto answer the same case,
                     so a caller that keeps the product (TAT's proof
                     construction) can replay it; the empty future list means
                     the write-back above cannot trigger, so it never reaches
                     L2/L1 (§2.3). *)
                  (Future.value (Phi_Proof_Store.zero_times, "-"), sequent')
          end
  end

fun hammer_or_AoA args ctxt sequent =
  let val (fut, sequent') = hammer_or_AoA' args ctxt sequent
   in (Future.map snd fut, sequent') end

(* `by aoa` and `by hammer_or_aoa` ≈ hammer_or_AoA (§2.3); always async_mode = Sync.  All five
   give-up reasons render through the one give_up_message (§6.2); the core layers
   throw only structured exceptions; agent_cost at the method layer goes to
   plain tracing.  The text future is deliberately dropped — the text was
   already stored inside hammer_or_AoA; do not join it. *)
fun hammer_or_aoa_method _ (*using*) (ctxt, sequent) = Seq.make (fn () =>
  if is_dummy sequent then NONE
  else
    (* record point (EVENT_LOG_PLAN 7): written as a capture-and-dispatch rather
       than a `handle` so that an Interrupt_Breakdown can be RECORDED at this last
       station before Isar and then let through unchanged; a catch-all `handle` arm
       is rejected by the ML compiler, and \<^try> would re-raise the interrupt
       before any arm of ours ran. *)
    (case Exn.capture_body (fn () =>
            hammer_or_AoA {fact_override = Sledgehammer_Fact.no_fact_override,
                           proof_id = NONE, hammer_timeout = NONE,
                           async_mode = Phi_Sledgehammer_Solver.Sync,
                           read_store = NONE, write_store = NONE,
                           task = usual, user_operations = []} ctxt sequent) of
       Exn.Res (_, sequent') => SOME (Seq.Result (ctxt, sequent'), Seq.empty)
       (* a give-up gets its cost line; the engine's Internal_Failure, which
          hammer_or_AoA reraises on purpose (§2.9), none, since no agent ran;
          anything else is recorded, and method_error re-raises it *)
     | Exn.Exn exn =>
         ((case exn of
             Agent_Give_Up (_, _, cost) => tracing (string_of_cost cost)
           | Phi_Sledgehammer_Solver.Auto_Fail (Phi_Sledgehammer_Solver.Internal_Failure _) => ()
           | _ => Exception_Log.record_breakdown "hammer_or_aoa_method (arrival at Isar)" exn);
          method_error exn)))


(*** Query by name RPC — reuses the AoA query tool's Python core ***)

local open MessagePackBinIO.Pack MessagePackBinIO.Unpack in

fun query_by_name (context : Context.generic) (kind : Universal_Key.entity_kind, name : string)
    : string * bool =
  let
    val su = Context_Callbacks.static_context_unpacker context
    val cmd : (Universal_Key.entity_kind * string, string * bool)
              Remote_Procedure_Calling.command = {
      name = \<^unchecked_name>\<open>IsaMini.query_by_name\<close>,
      arg_schema = packPair (Universal_Key.pack_entity_kind', packString),
      ret_schema = unpackPair (unpackString, unpackBool),
      callback = [Universal_Key.make_universal_key_callback su,
                  make_retrieve_entity_callback make_thm_roles su,
                  Semantic_Store.make_links_callback (Context.proof_of context)],
      timeout = NONE
    }
  in Remote_Procedure_Calling.call_command cmd (kind, name) end

end (*local*)


end
