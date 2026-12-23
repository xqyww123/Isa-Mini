theory Test_MetaConjFromMultiShows
  imports Complex_Main Minilang_AoA.Minilang_AoA
begin

declare [[AoA_driver="test.MetaConjFromMultiShows"]]

(* Why3 VCs use multiple shows. The agent must receive two root goals. *)
lemma
  shows "(P::bool)"
  and "(Q::bool)"
  by aoa

end
