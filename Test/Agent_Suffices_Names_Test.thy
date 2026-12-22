theory Agent_Suffices_Names_Test
  imports Minilang_AoA.Minilang_AoA
begin

ML \<open>
local
  open MiniLang_Agent
  val ctxt = Named_Target.theory_init \<^theory>
    |> MiniLang_Agent_AoA.configure_for_minilang
  val occupied = Proof_Context.put_thms false ("suffices_premise1", SOME [@{thm TrueI}]) ctxt
  val original = \<^prop>\<open>(0::nat) = 0\<close>
  val lower = "0 \<le> n"
  val upper = "n \<le> 1"
  fun check label b = if b then () else error label

  fun verify expect (s, msgs) =
    let
      val c = Minilang.context_of s
      val (SOME (_, goal), 1) = Minilang.leading_goal_data s
      val [(vars, items)] =
        map_filter (fn Minilang.New_Items data => SOME data | _ => NONE) msgs
      val (residual, expected) = expect (map fst vars)
      val _ = check "residual goal" (goal aconv Syntax.read_prop c residual)
      fun verify_fact ((name, text), (reported, prop)) =
        let val [th] = Proof_Context.get_thms c name
        in
          check name (name = reported andalso prop aconv Syntax.read_prop c text
            andalso Thm.prop_of th aconv prop)
        end
    in ListPair.appEq verify_fact (expected, items) end

  fun run (mode, start) =
    let
      val counter = Synchronized.var "Agent_Suffices_Names_Test" start
      val cfg = (fst default_cfg, snd default_cfg, {prem_counter = counter}, mode)
      fun execute cmd = Minilang.record_reporter (interpret cfg cmd)
      fun step cmd = fst o execute cmd
      fun tactic name facts : xcmd =
        TACTIC (Method.check_name ctxt (name, Position.none), "", facts, [], NONE)
      fun rule reference = RULE ([FactByName reference], [])
      fun test_block c assumes conclusion expect finish =
        let
          val initial = Minilang.INIT c (Goal.init (Thm.cterm_of c original))
          val block = step (SUFFICES ([("n", SOME "nat")], assumes, conclusion)) initial
          val normal = execute (END []) (step (tactic "simp" []) block)
          val skipped = execute (SORRY_END_ALL NONE) block
          val _ = List.app (verify expect) [normal, skipped]
          val finished = fst normal |> step finish |> step (END [])
          val th = Minilang.conclude c finished
          val _ = check "proved original goal" (Thm.no_prems th andalso
            Thm.prop_of (Goal.conclude th) aconv original andalso not (Thm_Deps.has_skip_proof [th]))
        in [normal, skipped] end
      fun test c assumes conclusion expected reference =
        test_block c assumes conclusion
          (fn vars => (check "unexpected variables" (vars = ["n"]); (upper, expected)))
          (rule reference)
      val implication = "n \<le> 1 \<longrightarrow> n \<le> 1"
      val _ = test ctxt [(SOME "Hlo_t", lower)] implication
        [("Hlo_t", lower), ("suffices_premise0", upper)] "suffices_premise0"
      val _ = test ctxt [] "n \<le> 1 \<longrightarrow> 1 \<le> n \<longrightarrow> n \<le> 1"
        [("suffices_premise0", upper), ("suffices_premise1", "1 \<le> n")] "suffices_premise0"
      val exits = test occupied [(SOME "suffices_premise0", lower)] implication
        [("suffices_premise0", lower), ("suffices_premise2", upper)] "suffices_premise2"
      val _ = List.app (fn (s, _) =>
        check "occupied name" (Thm.eq_thm_prop
          (Proof_Context.get_thm (Minilang.context_of s) "suffices_premise1", @{thm TrueI}))) exits
      val _ = test_block ctxt [] "\<forall>x\<in>{n}. x\<in>{n}"
        (fn vars =>
          let val ["n", x] = vars
              val member = x ^ " \<in> {n}"
          in (member, [("suffices_premise0", member)]) end)
        (rule "suffices_premise0")
      val _ = test_block ctxt [(SOME "Hlo_t", lower)]
        ("\<forall>x\<in>{n}. \<forall>y\<in>{x}. " ^ implication)
        (fn vars =>
          let val ["n", x, y] = vars
          in (upper, [("Hlo_t", lower), ("suffices_premise0", x ^ " \<in> {n}"),
            ("suffices_premise1", y ^ " \<in> {" ^ x ^ "}"), ("suffices_premise2", upper)])
          end)
        (rule "suffices_premise2")
      val auto = tactic "auto" [FactByName "suffices_premise0"]
      val _ = test_block ctxt [] "Ball {True} (HOL.implies (n \<le> 1))"
        (fn vars =>
          let val ["n", x] = vars
          in (x, [("suffices_premise0", x ^ " \<in> {True}"), ("suffices_premise1", upper)])
          end)
        auto
      (* Logic.close_prop drops the unused nat fix, leaving just the bool binder. *)
      val _ = test_block ctxt [] "HOL.All (HOL.implies False)"
        (fn vars => (the_single vars, [("suffices_premise0", "False")])) auto
      val _ = check "local names consumed the session counter" (Synchronized.value counter = start)
      val _ = test ctxt [(NONE, lower)] implication
        [("premise" ^ string_of_int start, lower), ("suffices_premise0", upper)] "suffices_premise0"
    in check "explicit assumption counter" (Synchronized.value counter = start + 1) end
in
  val _ = List.app run [(LIVE, 17), (REPLAY, 0)]
  val _ = writeln "ALL PASS: Agent_Suffices_Names_Test"
end
\<close>

end
