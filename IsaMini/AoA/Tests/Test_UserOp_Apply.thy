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

(*Reset before each test, even when the REPL reuses this theory.*)
ML \<open>
val replay_calls = Synchronized.var "replay_calls" (Symtab.empty : int Symtab.table)
fun replay_call name =
  Synchronized.change_result replay_calls (fn tab =>
    let val n = the_default 0 (Symtab.lookup tab name) + 1
     in (n, Symtab.update (name, n) tab) end)
\<close>
method_setup replay_probe = \<open>Scan.lift Parse.name >> (fn name => fn _ => SIMPLE_METHOD (fn st =>
  (case (name, replay_call name) of
     ("reset", _) => Synchronized.change replay_calls (K Symtab.empty)
   | ("prefix", 1) => ()
   | ("prefix", _) => error "Repeated the successful prefix"
   | ("live", 1) => raise Exn.Interrupt_Breakdown
   | ("retry", 1) => raise Exn.Interrupt_Breakdown
   | ("twice", 1) => raise Exn.Interrupt_Breakdown
   | ("twice", 2) => raise Exn.Interrupt_Breakdown
   | ("ordinary", 1) => error "ordinary failure"
   | ("mixed", 1) => raise Par_Exn.make [Exn.Interrupt_Breakdown, ERROR "mixed failure"]
   | _ => (); Seq.single st)))\<close>

declare [[AoA_driver="test.UserOp_Apply"]]

lemma "(x::int) * x \<ge> 0 \<and> (y::int) * y \<ge> 0"
  by aoa

end
