theory Agent_Witness_Closed_Test
  imports Minilang_AoA.Minilang_AoA
begin

ML \<open>
local
  open MiniLang_Agent
  val ctxt = MiniLang_Agent_AoA.configure_for_minilang \<^context>
  val solved = Minilang.INIT ctxt (Goal.init \<^cprop>\<open>True\<close>) |> Minilang.SIMP []
  val _ = if Thm.no_prems (Minilang.leading_proof_sequent_of solved) then ()
          else error "Expected a solved goal"
  fun check () =
    (ignore (check_command solved (WITNESS ["0"])); error "Witness accepted a closed goal")
    handle Minilang.OPR_FAIL (Minilang.INVALID_OPR,
      "The proof goal is not led by an existential quantification") => ()
in
  val _ = check ()
  val _ = check ()
end
\<close>

end
