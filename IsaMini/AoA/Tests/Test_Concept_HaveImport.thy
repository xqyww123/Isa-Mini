theory Test_Concept_HaveImport
  imports Minilang_AoA.Minilang_AoA Concept.Concept
begin

declare [[AoA_driver="test.Concept_HaveImport"]]

concept 'a mon = car :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + e :: 'a
  + assumes e_in: "e \<in> car" and closed: "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> op x y \<in> car"

lemma (in mon) op_e [concept_export]: "op e e \<in> car" sorry

consts R :: "nat \<Rightarrow> bool" gm :: "nat \<Rightarrow> nat mon"

lemma r_mon: "R n \<Longrightarrow> mon (gm n)" sorry

lemma
  assumes h: "R 0"
  shows "mon.op (gm 0) (mon.e (gm 0)) (mon.e (gm 0)) \<in> mon.car (gm 0)"
  by aoa

end
