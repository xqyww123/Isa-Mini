theory Test_Simplify_growing imports
  Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.Simplify_growing"]]
setup \<open>Config.put_global Pre_Simproc.simplify_timeout_seconds 2\<close>

text \<open>
  A rule that makes the term grow without end against a simp rule: @{text "fg"} rewrites
  @{text "f a"} to @{text "g a"}, the simp rule @{text "gf"} turns it into
  @{text "f (Suc a)"}, and so on. No term repeats, so the simplifier's loop detection does not
  catch it, and the static self-loop check does not flag @{text "fg"}. The rule @{text "ha"}
  loops alone, so it rewrites only its target @{text "a"}, inside the growing term.
\<close>

consts f :: \<open>nat \<Rightarrow> nat\<close> g :: \<open>nat \<Rightarrow> nat\<close> k :: \<open>nat \<Rightarrow> nat\<close>
  P :: \<open>nat \<Rightarrow> bool\<close> a :: nat

lemma gf [simp]: "g y = f (Suc y)" sorry
lemma fg: "f x = g x" sorry
lemma ha: "a = k a" sorry

theorem "P (f a)"
  by  aoa

end
