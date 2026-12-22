theory Agent_Hammer_Replay_Test
  imports Minilang_AoA.Minilang_AoA
begin

ML \<open>
local
  structure A = MiniLang_Agent
  val ctxt = MiniLang_Agent_AoA.configure_for_minilang \<^context>
  val state = Minilang.INIT ctxt (Goal.init \<^cprop>\<open>True \<and> True\<close>)
  val times = Phi_Proof_Store.times_of_ms (100, 100)
  val partial = "(rule conjI, rule TrueI)"
  fun run mode method =
    let
      val cfg = (fst A.default_cfg, snd A.default_cfg,
        {prem_counter = Synchronized.var "Agent_Hammer_Replay_Test" 0}, mode)
      val cmd = A.HAMMER ([], 30, SOME (method, times))
    in Minilang.record_reporter (A.interpret cfg cmd) state end
  fun check mode method =
    let
      val (s, msgs) = run mode method
      val _ = if Thm.no_prems (Minilang.leading_proof_sequent_of s) then ()
              else error "Unsolved goal"
      fun proof (Minilang.Internal (Minilang.SH_PRF (text, _))) = SOME text
        | proof (Minilang.Goals (_ :: _)) = error "Leaked partial replay"
        | proof _ = NONE
    in
      (case map_filter proof msgs of
        [text] => text
      | _ => error "Expected one proof record")
    end
in
  val _ =
    (ignore (run A.REPLAY partial); error "Strict replay accepted partial progress")
    handle Minilang.OPR_FAIL (Minilang.PROOF_FAIL, msg) =>
      if String.isSubstring "did not close the selected goal" msg then ()
      else error msg
  val replacement = check A.LIVE partial
  val _ = if replacement <> partial andalso check A.REPLAY replacement = replacement
          then () else error "Expected a replayable replacement"
end
\<close>

end
