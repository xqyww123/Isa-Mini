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

(*Each method fails on its first n calls, then succeeds without changing the goal.*)
ML \<open>
fun fail_first n exn =
  let val remaining = Synchronized.var "fail_first" n
   in Scan.succeed (fn _ => SIMPLE_METHOD (fn st =>
        if Synchronized.change_result remaining (fn k => (k > 0, k - 1))
        then Exn.reraise exn else Seq.single st))
  end
\<close>
method_setup live_breakdown = \<open>fail_first 1 Exn.Interrupt_Breakdown\<close>
method_setup replay_breakdown = \<open>fail_first 1 Exn.Interrupt_Breakdown\<close>
method_setup replay_twice = \<open>fail_first 2 Exn.Interrupt_Breakdown\<close>
method_setup replay_error = \<open>fail_first 1 (ERROR "ordinary failure")\<close>
method_setup replay_mixed = \<open>fail_first 1
  (Par_Exn.make [Exn.Interrupt_Breakdown, ERROR "mixed failure"])\<close>

declare [[AoA_driver="test.UserOp_Apply"]]

lemma "(x::int) * x \<ge> 0 \<and> (y::int) * y \<ge> 0"
  by aoa

end
