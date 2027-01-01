theory Test_ProveInTime_Schematic
  imports Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.ProveInTime_Schematic"]]

lemma schematic_pit_test: "(x::int) * x \<ge> 0" (is "?lhs \<ge> _")
  by    aoa

end
