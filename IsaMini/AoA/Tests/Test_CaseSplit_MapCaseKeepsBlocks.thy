theory Test_CaseSplit_MapCaseKeepsBlocks
  imports Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.CaseSplit_MapCaseKeepsBlocks"]]

lemma t_bool: assumes p: "\<And>x. P x" and q: "\<And>x. Q x" shows "P (b::bool) \<and> Q b"
  by aoa

end
