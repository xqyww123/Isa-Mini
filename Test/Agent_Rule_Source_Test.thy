theory Agent_Rule_Source_Test
  imports Minilang_AoA.Minilang_AoA
begin

lemma lt_cases [consumes 2]:
  "(x::nat) < y \<Longrightarrow> y < z \<Longrightarrow> (x < z \<Longrightarrow> P) \<Longrightarrow> P"
  by auto

lemmas split_rules = nat.exhaust lt_cases

context
  fixes i :: int and x :: nat and P :: "int \<Rightarrow> bool" and Q :: "nat \<Rightarrow> bool"
begin

ML \<open>
local
  open MiniLang_Agent
  val ctxt = Config.put Minilang.consumes_policy "subgoals" \<^context>
  fun state prop = Minilang.INIT ctxt (Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt prop)))
  val read = read_single_rule ctxt
  fun check label b = if b then () else error label
  fun replay s cmd expected =
    let
      val config = (fst default_cfg, snd default_cfg,
                    {prem_counter = Synchronized.var "Agent_Rule_Source_Test" 0}, REPLAY)
      val (_, msgs) = Minilang.record_reporter (interpret config cmd) s
      val goals = the (get_first (fn Minilang.Goals gs => SOME gs | _ => NONE) msgs)
    in check "replayed consume premises" (take (length expected) goals = expected) end
  val si = state "P i"
  val sx = state "Q x"
  val bound = "[xwhere k = \<open>(0::int)\<close>]"
  val induct = "int_le_induct" ^ bound
  val le = Syntax.read_prop ctxt "i \<le> 0"
  val split = "split_rules(2)[xwhere y = \<open>(1::nat)\<close>]"
  val finished = "split_rules(2)[xwhere y = \<open>(1::nat)\<close>, xwhere ?z = \<open>2\<close>]"
in
  val _ = check "ambiguous rule" (is_none (try read "split_rules"))
  val _ = check "unknown variable" (is_none (try read "lt_cases[xwhere bad = 1]"))
  val SOME ai = Minilang.analyze_induct si (Syntax.read_term ctxt "i") (SOME [read induct])
  val _ = check "no schematic k" (#consume_premises ai = [le])
  val _ = List.app (fn src =>
    replay si (INDUCT ("i", NONE, [], [], SOME src, true, [])) [le])
    [induct, "\"int_le_induct\"[xwhere ?k = \<open>(0::int)\<close>]"]

  val SOME ax = Minilang.analyze_case_split sx (Syntax.read_term ctxt "x") (SOME (read split))
  val _ = check "only z left" (fold Term.add_var_names (#consume_premises ax) [] = [("z", 0)])
  val _ = replay sx (CASE_SPLIT ("x", NONE, SOME finished, true, []))
    (map (Syntax.read_prop ctxt) ["x < 1", "(1::nat) < 2"])
end
\<close>

end

end
