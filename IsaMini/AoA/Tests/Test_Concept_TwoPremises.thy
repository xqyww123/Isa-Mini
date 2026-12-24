theory Test_Concept_TwoPremises
  imports Minilang_AoA.Minilang_AoA Concept.Concept
begin

declare [[AoA_driver="test.Concept_TwoPremises"]]

concept 'a mon = car :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + e :: 'a
  + assumes e_in: "e \<in> car" and closed: "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> op x y \<in> car"

consts R :: "'a mon \<Rightarrow> bool"
  c :: 'a

lemma r_mon: "R A \<Longrightarrow> mon A" sorry

lemma two_induct [case_names base]:
  "mon S \<Longrightarrow> mon T \<Longrightarrow> (R S \<Longrightarrow> P c) \<Longrightarrow> P x" sorry

lemma c_in: "R A \<Longrightarrow> R B \<Longrightarrow> c \<in> mon.car A \<or> c \<in> mon.car B" sorry

lemma
  fixes S T :: "'a mon"
  assumes s: "R S" and t: "R T"
  shows "x \<in> mon.car S \<or> x \<in> mon.car T"
  by aoa

end
