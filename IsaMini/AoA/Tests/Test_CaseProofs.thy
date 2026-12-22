theory Test_CaseProofs
  imports Minilang_AoA.Minilang_AoA
begin

datatype case_tree = Tip | Fork case_tree case_tree

fun mirror_tree where
  "mirror_tree Tip = Tip"
| "mirror_tree (Fork x y) = Fork (mirror_tree y) (mirror_tree x)"

declare [[AoA_driver="test.CaseProofs"]]

lemma case_proofs:
  fixes b :: bool and p :: "nat \<times> nat" and xs :: "nat list" and t :: case_tree
  shows "b \<or> \<not> b" and "(fst p, snd p) = p" and "rev (rev xs) = xs"
    and "mirror_tree (mirror_tree t) = t"
  by aoa

end
