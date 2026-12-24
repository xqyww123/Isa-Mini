theory Test_DeclaredExperience
  imports Complex_Main Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.DeclaredExperience"]]

declare [[proof_experience derivative_by_intros
  when_to_use \<open>Establishing the derivative of a function.\<close>
  goal_patterns "DERIV ?f ?x :> ?D"
  experience \<open>Use `Obvious with facts derivative_eq_intros` for derivative goals; it also discharges a pre-simplified derivative value.\<close>]]

lemma t1: "(1::real) \<le> 2"
  by aoa

end
