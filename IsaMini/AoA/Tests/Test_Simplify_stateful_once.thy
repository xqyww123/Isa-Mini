theory Test_Simplify_stateful_once imports
  Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.Simplify_stateful_once"]]
setup \<open>Config.put_global Pre_Simproc.simplify_timeout_seconds 2\<close>

text \<open>
  Two rules that each loop alone, @{text "a = a + 0"} and @{text "a = 0 + a"}, given as
  propositions, which are proved in time, so that a Rewrite with them rewrites through
  once-simprocs. The rewriting ends.
\<close>

consts P :: \<open>nat \<Rightarrow> bool\<close> a :: nat

theorem "P a"
  by  aoa

end
