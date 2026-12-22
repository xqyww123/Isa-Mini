theory Test_BranchExhaustiveness
  imports Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.BranchExhaustiveness"]]

lemma branch_checks:
  fixes P Q :: bool
  shows "P \<or> \<not> P" and "Q \<or> \<not> Q" and "P \<or> \<not> P" and "P \<or> \<not> P"
  by aoa

end
