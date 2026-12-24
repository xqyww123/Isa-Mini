theory Test_Concept_InductPremises
  imports Minilang_AoA.Minilang_AoA Concept.Concept
begin

declare [[AoA_driver="test.Concept_InductPremises"]]

concept 'a mon = car :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + e :: 'a
  + assumes e_in: "e \<in> car" and closed: "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> op x y \<in> car"

context mon
begin

inductive pw :: "'a \<Rightarrow> bool" where
  base: "pw e" | step: "pw x \<Longrightarrow> pw (op x x)"

end

lemma
  fixes S :: "'a mon"
  assumes h: "mon.pw S x"
  shows "x \<in> mon.car S"
  by aoa

end
