theory Test_UserOp_Apply
  imports Sample_Plugin
begin

(*a method that fills the thread's stack*)
method_setup overflow = \<open>Scan.succeed (fn _ => SIMPLE_METHOD (fn _ =>
  let fun f n = 1 + f (n + 1) in (f 0 : int; Seq.empty) end))\<close>

(*a constant on which the simplifier fills the stack*)
definition trap :: "bool \<Rightarrow> bool" where "trap P = P"
simproc_setup fill_stack ("trap P") = \<open>K (K (fn _ =>
  let fun f n = 1 + f (n + 1) in (f 0 : int; NONE) end))\<close>

declare [[AoA_driver="test.UserOp_Apply"]]

lemma "(x::int) * x \<ge> 0 \<and> (y::int) * y \<ge> 0"
  by aoa

end
