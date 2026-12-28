theory Test_Simplify_recurring imports
  Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.Simplify_recurring"]]
setup \<open>Config.put_global Pre_Simproc.simplify_timeout_seconds 2\<close>

text \<open>
  Two rules under which a term recurs inside its own result: @{text "f a"} becomes
  @{text "g a"} by @{text "p"} and @{text "h (f a)"} by @{text "q"}. Neither rule loops alone,
  so the static self-loop check flags neither.
\<close>

consts f :: \<open>nat \<Rightarrow> nat\<close> g :: \<open>nat \<Rightarrow> nat\<close> h :: \<open>nat \<Rightarrow> nat\<close>
  P :: \<open>nat \<Rightarrow> bool\<close> a :: nat

lemma p: "f x = g x" sorry
lemma q: "g x = h (f x)" sorry

theorem "P (f a)"
  by  aoa

end
