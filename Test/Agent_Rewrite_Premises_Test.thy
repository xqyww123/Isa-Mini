theory Agent_Rewrite_Premises_Test
  imports Minilang_AoA.Minilang_AoA
begin

consts f :: "nat \<Rightarrow> nat"
consts Q :: "nat \<Rightarrow> bool"
definition P where "P x = Q x"
definition g where "g (x::nat) = x"
lemma wrap: "f x = g (f x)" by (simp add: g_def)

context fixes a b c d :: nat
begin

ML \<open>
local
  open MiniLang_Agent
  val ctxt = MiniLang_Agent_AoA.configure_for_minilang \<^context>
  val prop = Syntax.read_prop ctxt
  val term = Syntax.read_term ctxt
  fun check label b = if b then () else error label
  fun named name props = ((Binding.name name, []), map (rpair []) props)
  val original = ["P (f a)", "P (f b)", "P (f c)"]
  val s = Minilang.INIT ctxt (Goal.init \<^cprop>\<open>False\<close>)
    |> Minilang.HAVE []
       [named "h" original, named "premise0" original, named "premise1(2)" ["Q a"],
        ((Binding.qualify true "1" (Binding.name "IH"), []), map (rpair []) original)]
       [named "claim" ["P (f d)"]]
  fun expect state names props =
    check (commas names) (eq_list (op aconv)
      (map Thm.prop_of (Minilang.resolve_simplify_premises (Minilang.context_of state) names),
       map prop props))
  val inner = s |> Minilang.HAVE [] [named "h" ["Q b", "Q c"]] [named "inner" ["True"]]
  val literal = s |> Minilang.HAVE [] [named "h(2)" ["Q a", "Q b"]] [named "literal" ["True"]]
  fun preflight names = MiniLang_Agent_AoA.check_looping_rules (K s) ("$init", ["wrap"], false, names)
  fun run mode start rules names bindings =
    let val config = (fst default_cfg, snd default_cfg,
                      {prem_counter = Synchronized.var "Rewrite" start}, mode)
        val cmd = SIMPLIFY (rules, false, names, false, bindings)
    in Minilang.record_reporter (interpret config cmd) s end
  val safe = (FactByName "P_def", NONE)
  fun targeted ts = (FactByName "wrap", SOME (map term ts))
  fun stale msgs = exists (fn Minilang.Internal (SIMPLIFY_TARGETS_STALE _) => true | _ => false) msgs
  fun final msgs = the (get_first
    (fn Minilang.Internal (INTRO_BINDINGS {final, ...}) => SOME final | _ => NONE) msgs)
  fun goal state = Thm.term_of (Thm.cprem_of (Minilang.leading_proof_sequent_of state) 1)
  fun invalid name =
    let val names = ["h(1)", name]
    in
      check ("preflight " ^ name)
        ((preflight names; false) handle ERROR msg => String.isSubstring name msg);
      check ("operation " ^ name)
        ((run LIVE 0 [safe] names NONE; false)
         handle Minilang.OPR_FAIL (Minilang.INVALID_OPR, msg) => String.isSubstring name msg)
    end
in
  val _ = expect s ["h"] original
  val _ = expect s ["h(3)", "h(1)", "h(3)"] ["P (f c)", "P (f a)", "P (f c)"]
  val _ = expect s ["1.IH(3)"] ["P (f c)"]
  val _ = expect inner ["h(2)"] ["Q c"]
  val _ = expect literal ["h(2)"] ["Q a", "Q b"]
  val _ = expect literal ["h(2)(2)"] ["Q b"]
  val _ = List.app invalid ["h(0)", "h(4)", "h(x)", "h(1-2)", "h(1,2)", "h(1)[simp]", "unknown_h"]

  val [(0, _, [(_, target)])] = preflight ["h(3)"]
  val _ = check "only third member offered" (target aconv term "f c")
  val rules = [targeted ["f c"]]
  val (changed, msgs) = run LIVE 0 rules ["h(3)"] NONE
  val _ = check "selected target" (not (stale msgs) andalso goal s aconv goal changed)
  val _ = expect changed ["premise2"] ["P (g (f c))"]
  val _ = expect changed ["h"] original
  val _ = expect changed ["premise0"] original
  val _ = expect changed ["premise1(2)"] ["Q a"]
  val (replayed, replay_msgs) = run REPLAY 42 rules ["h(3)"] (SOME (final msgs))
  val _ = check "replayed bindings" (final msgs = final replay_msgs)
  val _ = expect replayed ["premise2"] ["P (g (f c))"]

  (* Keep a safe rewrite so that dropping the stale rule still makes progress. *)
  val _ = List.app (fn old =>
    let val (state, reports) = run LIVE 0 [safe, targeted ["f c", old]] ["h(3)"] NONE
    in check "stale whole rule" (stale reports); expect state ["premise2"] ["Q (f c)"] end)
    ["f a", "f d"]

  val (_, batch) = run LIVE 0 [safe] ["h"] NONE
  val last = List.last (snd (final batch))
  val renamed = {internal_term = #internal_term last, external_name = "premise2", pretty = #pretty last}
  val (_, mixed) = run LIVE 0 [safe] ["h"] (SOME ([], [renamed]))
  val _ = check "reserve later explicit name"
    (map #external_name (snd (final mixed)) = ["premise3", "premise4", "premise2"])
end
\<close>

end
end
