theory Agent_Contextual_Thms_Test
  imports Minilang_AoA.Minilang_AoA
begin

consts mark :: "nat \<Rightarrow> bool"

ML \<open>
local
  val ctxt = MiniLang_Agent_AoA.configure_for_minilang \<^context>
  val initial = Minilang.INIT ctxt
    (Goal.init \<^cprop>\<open>True \<Longrightarrow> mark (Suc 0) \<Longrightarrow> False\<close>)
  val (_, state) = Minilang.INTRO Minilang.SINGLE_GOAL (SOME false) NONE
    (SOME [SOME "localMark", SOME "localMark"]) initial
  val context = Context.Proof (Minilang.context_of state)
  val cache = Universal_Key.new_thm_uk_cache ()
  fun entries filters = MiniLang_Agent_AoA.contextual_thms cache filters state
  val both as [first, second] = entries NONE
  fun check label b = if b then () else error label
  fun expect filters expected =
    check (commas (map snd expected)) (entries (SOME filters) = expected)
  val (key, thm, _, _, display) =
    Universal_Key.key_of_theorem NONE context "localMark(2)"
  val theories = map #1 (#2 (Universal_Key.thm_constituents context thm))
  val (scope, _) = Context_Callbacks.mk_thm_scope_filter context context
    true [] ["CoNtExTuAl_ThMs"]
in
  val _ = check "original references"
    (map snd both = ["localMark(1)", "localMark(2)"] andalso #1 second = key)
  val _ = expect ([], [], [], [], ["loCAL", "MaRk"]) both
  val _ = expect ([], [], [], [], ["mark", "(1)"]) [first]
  val _ = expect ([], [], [], [], [display]) [second]
  val _ = expect ([], [], [], [], ["mark", "absent"]) []
  val _ = expect ([], ["mark (Suc _)"], [], [], []) [second]
  val _ = expect ([], ["mark 0"], [], [], []) []
  val _ = expect ([], [], ["nat"], [], []) [second]
  val _ = expect ([], [], ["int"], [], []) []
  val _ = expect ([], [], [], ["CoNtExTuAl_ThMs"], []) [second]
  val _ = expect ([], [], [], ["Absent_Theory_XYZ"], []) []
  val _ = expect (theories, [], [], [], ["(2)"]) []
  val _ = check "single theory and empty constituents"
    (scope [] andalso scope theories andalso not (scope ["Pure"]))
  val _ = expect ([], ["("], [], [], ["(2)"]) [second]
end
\<close>

end
