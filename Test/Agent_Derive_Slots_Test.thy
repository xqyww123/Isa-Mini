theory Agent_Derive_Slots_Test
  imports Minilang_AoA.Minilang_AoA
begin

definition slot_A :: bool where "slot_A = True"
definition slot_B :: bool where "slot_B = True"
definition slot_C :: bool where "slot_C = True"
definition slot_D :: bool where "slot_D = True"

lemma slot_a: slot_A by (simp add: slot_A_def)
lemma slot_b: slot_B by (simp add: slot_B_def)
lemma slot_c: slot_C by (simp add: slot_C_def)
lemmas slot_bc = slot_b slot_c
lemma slot_rule: "slot_A \<Longrightarrow> slot_B \<Longrightarrow> slot_C \<Longrightarrow> slot_D"
  by (simp add: slot_D_def)
lemma slot_hol: "\<forall>x::nat. x = 0 \<longrightarrow> slot_B \<longrightarrow> slot_D"
  by (simp add: slot_D_def)

ML \<open>
local
  open MiniLang_Agent
  structure P = MessagePackBinIO.Pack
  structure A = MiniLang_Agent_AoA
  val thy = \<^theory>
  val ctxt = Named_Target.theory_init thy
  val goal = Goal.init (Thm.cterm_of ctxt \<^prop>\<open>slot_D\<close>)
  val cfg = (fst default_cfg, snd default_cfg,
             {prem_counter = Synchronized.var "Agent_Derive_Slots_Test" 0}, REPLAY)
  fun named name = SOME (FactByName name)
  fun derive slots = SPECIALIZE ("derived", FactByName "slot_rule", [], slots)
  fun check cmd expected =
    let
      val (s, _) = Minilang.record_reporter (interpret cfg cmd) (Minilang.INIT ctxt goal)
      val thm = Proof_Context.get_thm (Minilang.context_of s) "derived"
    in
      if Thm.prop_of thm aconv Syntax.read_prop ctxt expected then ()
      else error ("Unexpected derived fact " ^ Thm.string_of_thm ctxt thm)
    end

  (* The cached method consumes exactly the premises the Derive left open. *)
  fun finish facts =
    [HAMMER ([], 30, SOME ("(rule derived[OF " ^ facts ^ "])",
                           Phi_Proof_Store.times_of_ms (100, 100))), END []]
  fun replay blob =
    (case Seq.pull (A.aoa_replay_method blob [] (ctxt, goal)) of
       SOME (Seq.Result (_, th), _) => if Thm.no_prems th then () else error "Open goal"
     | _ => error "Derive replay failed")

  (* Hand-pack the first command of each old stream, with no option wrapper. *)
  fun old_blob pack_fact rule fact =
    let
      val cmd = P.packPair (P.packString, P.packTuple4
        (P.packString, pack_fact, P.packList (P.packPair (P.packString, P.packString)),
         P.packList pack_fact)) ("SPECIALIZE", ("derived", rule, [], [fact]))
      val writes = cmd :: map (xcmd_packer thy) (finish "slot_b slot_c")
    in
      bytes_of_output (P.packPair (P.packString, P.packList I) ("", writes))
      |> Byte.bytesToString |> Bytes.string |> Base64.encode |> Bytes.content
    end
  val pair_blob = old_blob (P.packPair (P.packString, P.packOption P.packString))
    ("slot_rule", NONE) ("slot_a", NONE)
  val triple_blob = old_blob (P.packTuple3 (P.packString, P.packOption P.packString,
    P.packOption (P.packPair (P.packString, pack_times))))
    ("slot_rule", NONE, NONE) ("slot_a", NONE, NONE)
  val gap_blob = A.encode_blob thy ("", derive [NONE, named "slot_b"] :: finish "slot_a slot_c")
in
  val _ = check (derive [NONE, named "slot_b"]) "slot_A \<Longrightarrow> slot_C \<Longrightarrow> slot_D"
  val _ = check (derive [named "slot_a", NONE, named "slot_c"]) "slot_B \<Longrightarrow> slot_D"
  val _ = check (derive [NONE, named "slot_bc"]) "slot_A \<Longrightarrow> slot_D"
  val _ = check (SPECIALIZE ("derived", FactByName "slot_hol", [("x", "0::nat")],
                             [NONE, named "slot_b"])) "(0::nat) = 0 \<longrightarrow> slot_D"
  val _ = List.app (fn blob =>
    case A.decode_blob thy blob of
      ("", SPECIALIZE ("derived", FactByName "slot_rule", [], [SOME (FactByName "slot_a")]) :: _) =>
        replay blob
    | _ => error "Legacy Derive decoding") [pair_blob, triple_blob]
  val _ = if A.encode_blob thy ("", derive [named "slot_a"] :: finish "slot_b slot_c") = triple_blob
          then () else error "Derive encoding changed without gaps"
  val _ = case A.decode_blob thy gap_blob of
      ("", SPECIALIZE ("derived", FactByName "slot_rule", [],
                       [NONE, SOME (FactByName "slot_b")]) :: _) => replay gap_blob
    | _ => error "Derive gap lost"
  val _ = writeln "ALL PASS: Agent_Derive_Slots_Test"
end
\<close>

end
