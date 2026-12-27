theory Test_Induction_RuleDischargeKeepsCases
  imports Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.Induction_RuleDischargeKeepsCases"]]

consts side :: "nat \<Rightarrow> bool"
consts major :: "nat \<Rightarrow> bool"
consts Q :: "nat \<Rightarrow> bool"

lemma side_induct [consumes 2, case_names base step]:
  assumes "side k" and "major m" and "P 0" and "\<And>n. P n \<Longrightarrow> P (Suc n)"
  shows "P m"
proof (induct m)
  case 0
  show ?case by (rule assms(3))
next
  case (Suc n)
  then show ?case by (rule assms(4))
qed

lemma
  assumes s: "side 3" and mj: "major m" and q0: "Q 0" and qs: "\<And>n. Q n \<Longrightarrow> Q (Suc n)"
  shows "Q m"
  by aoa

end
