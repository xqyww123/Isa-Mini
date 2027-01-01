theory Test_ProveInTime_FreshTypeVar
  imports Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.ProveInTime_FreshTypeVar"]]

lemma "length (rev (rev (xs::nat list))) + length (rev (rev (ys::bool list))) = length xs + length ys"
  by    aoa

end
