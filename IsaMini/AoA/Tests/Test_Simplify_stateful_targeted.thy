theory Test_Simplify_stateful_targeted imports
  Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.Simplify_stateful_targeted"]]
setup \<open>Config.put_global Pre_Simproc.simplify_timeout_seconds 2\<close>

text \<open>
  Two rules that each loop alone, @{text "h1"} and @{text "h2"}, given by name, so that a
  Rewrite with them rewrites through targeted simprocs. The rewriting ends.
\<close>

consts f :: \<open>nat \<Rightarrow> nat\<close> g :: \<open>nat \<Rightarrow> nat\<close> P :: \<open>nat \<Rightarrow> bool\<close> a :: nat

lemma h1: "a = f a" sorry
lemma h2: "a = g a" sorry

theorem "P a"
  by  aoa

end
