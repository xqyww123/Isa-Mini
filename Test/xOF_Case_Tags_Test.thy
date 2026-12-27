theory xOF_Case_Tags_Test
  imports Minilang.Minilang
begin

text \<open>
  Minilang's own xOF (@{ML Minilang_Aux.xOF}, the one of a theory without session Concept)
  keeps the case tags of the rule, as @{attribute of} and @{attribute "where"} keep them: a
  consumed premise filled lowers what is consumed by one, and the premises of its fact are
  consumed; a case premise filled loses its case, and the premises of its fact are named "".
  The rows are those of session Concept's Xof_Test, section "Case tags", that have no concept
  premise.
\<close>

ML \<open>
(*what th consumes, and its cases with the names of their hypotheses, NONE where it names none*)
fun cases_of th =
  (Rule_Cases.get_consumes th,
   if AList.defined (op =) (Thm.get_tags th) "case_names"
   then SOME (map #1 (#1 (Rule_Cases.get th))) else NONE)

fun check name th expected =
  if cases_of th = expected then writeln ("ok: " ^ name)
  else error ("FAILED: " ^ name ^ ": " ^ \<^make_string> (cases_of th))
\<close>

definition Sc :: "nat set" where "Sc = UNIV"
definition pc :: "nat \<Rightarrow> bool" where "pc x \<longleftrightarrow> x = 0"

lemma tb [consumes 1, case_names yes [hy] no [hn]]:
  "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" by blast
lemma plain: "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" by blast
lemma tc [consumes 1]:
  "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" by blast
lemma tf [consumes 1, case_names yes]:
  "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" by blast
lemma tcc [consumes 1, case_names yes no, case_conclusion yes a1 a2]:
  "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" by blast
lemma tagged_imp [consumes 1, case_names one]:
  "x \<in> Sc \<Longrightarrow> pc 0 \<longrightarrow> 0 \<le> x" by simp

lemma s0: "(0::nat) \<in> Sc" by (simp add: Sc_def)
lemma ds0: "(1::nat) \<in> Sc \<Longrightarrow> (0::nat) \<in> Sc" by (simp add: Sc_def)
lemma all_sc: "\<forall>x. x \<in> Sc" by (simp add: Sc_def)
lemma p0: "pc 0" by (simp add: pc_def)
lemma b: "True" ..
lemma cb: "(1::nat) \<in> Sc \<Longrightarrow> True" ..
lemma cdb: "(1::nat) \<in> Sc \<Longrightarrow> (2::nat) \<in> Sc \<Longrightarrow> True" ..

ML \<open>
val both = SOME [("yes", ["hy"]), ("no", ["hn"])]
val _ = check "the rule" @{thm tb} (1, both)
val _ = check "a consumed premise filled: one fewer consumed, the cases kept"
  @{thm tb[xOF s0]} (0, both)
val _ = check "a consumed premise filled by a fact with a premise: that premise consumed"
  @{thm tb[xOF ds0]} (1, both)
val _ = check "a consumed premise filled by a fact read as a rule"
  @{thm tb[xOF all_sc]} (0, both)
val _ = check "a case premise filled: its case gone"
  @{thm tb[xOF _ b]} (1, SOME [("no", ["hn"])])
val _ = check "a case premise filled by a fact with a premise: that premise named \"\""
  @{thm tb[xOF _ cb]} (1, SOME [("", []), ("no", ["hn"])])
val _ = check "the last case premise filled"
  @{thm tb[xOF _ _ b]} (1, SOME [("yes", ["hy"])])
val _ = check "a rule without case tags gets none" @{thm plain[xOF s0]} (0, NONE)
val _ = check "the conclusion read as a rule: no case tags"
  @{thm tagged_imp[xOF s0 p0]} (0, NONE)
val _ = check "both case premises filled, the first by a fact with a premise: no case"
  @{thm tb[xOF _ cb b]} (1, SOME [])
val _ = check "a consumed premise and a case premise filled at once"
  @{thm tb[xOF s0 cb]} (0, SOME [("", []), ("no", ["hn"])])
val _ = check "a case premise filled by a fact with two premises"
  @{thm tb[xOF s0 cdb]} (0, SOME [("", []), ("", []), ("no", ["hn"])])
val _ = check "two premises filled one by one, the fact of the first read as a rule"
  @{thm tb[xOF all_sc cb]} (0, SOME [("", []), ("no", ["hn"])])
val _ = check "a count without case names" @{thm tc[xOF s0]} (0, NONE)
val _ = check "fewer names than cases: the named one filled" @{thm tf[xOF _ b]} (1, SOME [])
val _ = check "fewer names than cases: an unnamed one filled"
  @{thm tf[xOF _ _ cb]} (1, SOME [("yes", [])])
val _ = check "the conclusions of a case kept"
  @{thm tcc[xOF s0]} (0, SOME [("yes", []), ("no", [])])
val _ =
  if map #2 (#1 (Rule_Cases.get @{thm tcc[xOF s0]})) = [["a1", "a2"], []]
  then writeln "ok: the names of the conclusions of a case"
  else error "FAILED: the names of the conclusions of a case"
val _ = check "xwhere keeps the tags" @{thm tb[xwhere x = 0]} (1, both)
\<close>

text \<open>the cases of the rule filled, in a proof\<close>

lemma "pc 0 \<or> \<not> pc 0"
proof (cases rule: tb[xOF s0])
  case yes
  then show ?thesis by simp
next
  case no
  then show ?thesis by simp
qed

lemma "True"
  using s0
proof (cases rule: tb[xOF _ cb])
  show "pc 0 \<Longrightarrow> (1::nat) \<in> Sc" by (simp add: Sc_def)
next
  case no
  show ?thesis ..
qed

end
