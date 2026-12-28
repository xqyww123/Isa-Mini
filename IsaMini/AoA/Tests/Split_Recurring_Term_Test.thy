theory Split_Recurring_Term_Test
  imports User_Operation_Test_Base
begin

text \<open>
  The split segment at the entry of \<open>by aoa\<close> (\<open>Goal_Preprocess.split_race\<close>) under simp
  rules with which a term recurs inside its own result: \<open>f 0\<close> becomes \<open>g 0\<close> by \<open>p\<close> and
  \<open>h (f 0)\<close> by \<open>q\<close>. The loop detection is off in the segment's stages, so \<open>auto\<close> and
  \<open>clarsimp\<close> each run into their timeout and the segment goes on to the custom split, as on
  stock Isabelle; the detection's error does not escape the segment.
\<close>

consts f :: \<open>nat \<Rightarrow> nat\<close> g :: \<open>nat \<Rightarrow> nat\<close> h :: \<open>nat \<Rightarrow> nat\<close> P :: \<open>nat \<Rightarrow> bool\<close>

lemma p [simp]: "f x = g x" sorry
lemma q [simp]: "g x = h (f x)" sorry

ML \<open>
local
open User_Operation_Test
val ctxt = \<^context>
(*a goal large enough to set the segment off, with the recurring term in its first conjunct*)
val goal =
  HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj
    (\<^term>\<open>P (f 0)\<close> :: map (fn i => Free ("p" ^ string_of_int i, \<^typ>\<open>bool\<close>)) (1 upto 300)))
val st = Goal.init (Thm.cterm_of ctxt goal)
val _ = assert "the goal exceeds the threshold"
          (Infra_Filter.smart_size_of_term goal > Goal_Preprocess.preprocess_size_threshold)
in

val (st', script) = Goal_Preprocess.preprocess_split_recorded ctxt st
val _ = assert "the custom split is recorded" (script = "aoa_split_custom")
val _ = assert "the goal is split" (Thm.nprems_of st' > 1)

val _ = writeln "ALL PASS: Split_Recurring_Term_Test"
end
\<close>

end
