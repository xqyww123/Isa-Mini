theory Have_IH_Facts_Test
  imports Minilang.Minilang
begin

definition small :: "nat => bool" where "small n = (n < 5)"

text \<open>Check the leading context used by the induction premise picker.
  Only the proof of a HAVE sees its assumptions. A multi-theorem binding
  must shadow, and be shadowed by, a single fact of the same name.\<close>

ML \<open>
local
  val ctxt = Named_Target.theory_init \<^theory>
  val initial = Minilang.INIT ctxt (Goal.init \<^cprop>\<open>False\<close>)
  fun command text = Minilang.parse_cmds (Minilang.lex_cmds text)
  fun named name props = ((Binding.name name, []), map (rpair []) props)
  fun check label ok = if ok then () else error ("HAVE scope: " ^ label)
  fun visible state =
    let val ((_, facts), _) =
          Minilang.context_of_leading_goal (Minilang.print_state state)
    in filter (fn (n, _) => Minilang_Aux.base_name n = "ys") facts end
  fun expect state names =
    let
      val facts = visible state
      val props = Proof_Context.get_thms (Minilang.context_of state) "ys"
    in
      check "visible selectors" (map fst facts = names);
      check "resolved propositions"
        (eq_list (op aconv) (map snd facts, map Thm.prop_of props))
    end
  val outer = initial |> Minilang.HAVE [(Binding.name "n", SOME "nat", NoSyn)]
    [named "ys" ["n > 0", "small n"], named "" ["True"]]
    [named "outer" ["n = n"]]
  val inner = outer |> Minilang.HAVE'' []
    [named "ys" [\<^prop>\<open>True\<close>]] [named "inner" [\<^prop>\<open>True\<close>]]
  val close = command "APPLY (rule TrueI) END"
  fun check_unfolded state =
    check "wildcard unfolds indexed facts"
      (not (Term.exists_Const (fn (name, _) => name = \<^const_name>\<open>small\<close>)
        (snd (List.last (visible state)))))
  val unfold_all = command "UNFOLD small_def IN \"*\""
in
  val _ = expect outer ["ys(1)", "ys(2)"]
  val _ = check "flat state" (null (Minilang.get_local_facts outer))
  val _ = expect inner ["ys"]
  val _ = expect (inner |> Minilang.HAVE []
    [named "ys" ["n > 1", "n < 3"]] [named "innermost" ["True"]])
    ["ys(1)", "ys(2)"]
  val _ = expect (close inner) ["ys(1)", "ys(2)"]
  val _ = check "closed block" (null (visible (command "APPLY (rule refl) END" outer)))
  val unfolded = unfold_all outer
  val _ = expect unfolded ["ys(1)", "ys(2)"]
  val _ = check_unfolded unfolded
  val _ = initial
    |> Minilang.HAVE [] [named "ys(1)" ["small 3"]] [named "claim" ["True"]]
    |> unfold_all
    |> check_unfolded
  val _ = outer
    |> Minilang.map_context (Config.put Minilang.induct_auto_insert_facts true)
    |> command "INDUCT n"
end
\<close>

end
