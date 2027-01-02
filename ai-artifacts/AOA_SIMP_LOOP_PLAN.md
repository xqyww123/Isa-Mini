# AoA's simplifier fallback chains and the simplifier's loop detection — plan

Status: 2026-12-28, two stages; stage I accepted by review round 3, stage II (D8) by round 4 as conditional.
Stage I and section 5's new cases implemented and passed code review (round 1, no re-review); the texts of section 6
approved and in place; committed (Isa-Mini ebc5e2c). Steps 4 and 5 of section 7 checked on daily f4e21f3, which has both
exports.
Stage II re-derived 2026-12-29 under the detection the owner decided (generic_mksimps 170252d): section 8, accepted by
review (`aoa_simp_loop_review/stage2/review_stage2_judge.md`, no re-review); its open points decided (O1, O2, E7).
Daily moved to 80513d3, which has 170252d. S1 (section 8.2) checked there by the whole suite: 412/418, the 6 failures
those of the f4e21f3 baseline (`aoa_simp_loop_review/full_daily_80513d3_s1.txt`); code review passed
(`aoa_simp_loop_review/s1/review_s1_judge.md`, its one comment fix applied, no re-review). E4 and stage II implemented
and passed code review (`aoa_simp_loop_review/stage2_impl/review_code_judge.md`, its fixes applied, no re-review);
section 7 step 7 checked: 413/418, the 5 failures those of the S1 baseline with the same diffs
(`aoa_simp_loop_review/stage2_impl/full_daily_80513d3_stage2.txt`); committed (Isa-Mini d344e33 E4, 474a6cc stage II).
E8 (section 8.3) implemented and passed code review (`stage2_impl/review_e8_judge.md`, its nits applied, no re-review;
no whole-suite rerun needed): the 24 prove-in-time tests pass; probe `stage2_impl/pit_probe/`; committed (e53b86f).
All pushed. Section 8.6's cost probe done (2026-12-30, `aoa_simp_loop_review/probes/cost/SUMMARY.md`); E3 stands.
Whole suite on daily 537cbca (2026-12-30, `aoa_simp_loop_review/daily_537cbca/full.txt`): 407/418; every test of
this plan passes; the 5 failures of the S1 baseline, and 6 new ones outside this plan (query and search output:
`Query_BundleBareName`, `Query_BundleTruncate`, `QueryScalarStringField`, `QuerySearchSummary`, `AbbrevQuery`; and
`UnfoldSyntax`). Cause of `UnfoldSyntax`, shown by a probe (`aoa_simp_loop_review/unfold_syntax_investigation/`), very
likely of the other five: daily 356d7b3 changed `HOL.thy`, so HOL's theory hash and the semantic DB's keys changed,
and the user DB has no records under the new hash.
E9 (simp_conditions_once) implemented, checked on cslh19 and by the Rewrite and Simplify tests, passed code review.
Facts and the failing runs: `ai-artifacts/concept_minilang/failures_2026-12-27/simplify/REPORT.md`.
Measurements: `ai-artifacts/aoa_simp_loop_review/probes/steps/SUMMARY.md`.

## 1. Problem

- AoA has two simplifier fallback chains keyed on `Timeout.TIMEOUT`.
- `AUTO_SIMPLIFY` (`Agent/agent.ML`), which `Rewrite` compiles to; 10 s per attempt
  (`Pre_Simproc.simplify_timeout_seconds`):
  1. system simplifiers + the agent's rules;
  2. on timeout: the agent's rules only, reported as `SIMPLIFY_FALLBACK_NOSYS`;
  3. on timeout: every agent rule as a fire-at-most-once simproc (`SIMPLIFY_FALLBACK_ONCE_SIMPROC`);
  4. on timeout: the operation fails.
- `Goal_Preprocess.split_race` (`Agent/preprocess.ML`), run at the entry of `by aoa` on a large goal: `auto` for 8 s, then
  `clarsimp` for 8 s, then the custom split. Its `try_tac_timeout` catches only `Timeout.TIMEOUT`.
- Stateful simprocs in `AUTO_SIMPLIFY`'s attempts:
  - once-simprocs (`Looping_Simp.thms_to_once_simprocs`, auto_sledgehammer). In attempts 1 and 2 they come, on the live path,
    only from agent rules given as propositions that the static self-loop check flags: a flagged rule given by name goes
    through target selection and becomes targeted, or is dropped. In attempt 3: every agent rule.
  - targeted simprocs (`Minilang.thms_to_targeted_simprocs`): the agent's targeted rules, in every attempt.
- The shared tree's feature generic_mksimps adds loop detection to the simplifier (`simp_loop_detection`, default true;
  README section "Loop detection").
  - A cycle at one position is cut: its least term in the term order is left as it is, with a warning the agent never sees.
  - A term that recurs inside its own result raises a plain `error`.
- Effects on AoA, observed on the shared tree (033dd4e) by probes at tactic level:
  - A cycle of an agent rule against a system rule is cut, usually in favour of the system's normal form, so the agent's rule
    is defeated without notice.
    - `h8: 8 = 2^3` against `power_numeral` gives `log 8 x * 3 = log 2 x` in 14 ms; stock times out and attempt 2 gives
      `log 2 x / real 3 = log 2 x / 3`.
  - A recurring term raises an error that escapes `AUTO_SIMPLIFY`, where stock times out into the next attempt.
  - The same error escapes `split_race` and the entry, so `by aoa` fails before the agent starts, where stock goes on to the
    custom split (from the code; not probed).
  - The detection misfires on stateful simprocs: it identifies a step only by term and relation, so a run that ends on
    stock is cut or raises the error.
    - Once-simprocs from `x = f x`, `x = g x`: error; stock gives a result.
    - All-once `a = c`, `b = a`, `a = b`: "no change"; stock gives `P c`.
- Failing tests: `Simplify_stuck`, `Simplify_no_intro_bindings`.

## 2. Decisions

- D1–D7 are stage I (Fable, 2026-12-27/28). The owner approved the step bound (D1–D3) and the option name (D2), and the
  exports and the defect report (D4, D5). D8 is stage II, proposed by the owner: 「我建议在 Minilang 中把循环检测的模式改为
  探测到后直接报错，然后保留回退链」, approved for this plan with 「同意，给 mksimps 发请求，然后改写方案再审」.
- D1. Stage I: the detection is off in every attempt of both chains (by the exported config).
  - `AUTO_SIMPLIFY`: where `Simp_Steps.limited` is available, an attempt ends at N simplifier steps, with a backstop timeout;
    elsewhere by the timeout, as today.
  - `split_race`: its two 8 s stages stay as they are, with no step bound; `auto`'s classical search is not counted in
    simplifier steps, so time is its real bound. Its replay methods run the same stages (section 4).
  - Why a step bound:
    - its verdict does not depend on machine load; the slowest runs that ended within 10 s took 3.1-3.8 s at load 12-14,
      so a slowdown of three turns them into a fallback under a 10 s timeout;
    - one rule for every attempt: a count does not identify steps, so stateful simprocs need no classification, and the
      detection's misfire (D5) does not reach AoA.
  - Costs:
    - an attempt that does not end lasts min(N / rate, backstop): about 4.5 s for the `h8` cycle (22k steps/s, the fastest
      rate measured), stock's 10 s at 10k steps/s, the backstop below 3.3k steps/s. Measured rates are 1.6k-22k steps/s,
      so such an attempt takes from under half to three times stock's time; the chain's worst case rises from 30 s to 90 s.
    - One measured run needs the backstop to end at all: `mathd_numbertheory_202` ends at 28 s with 82,873 steps with the
      detection on, and with it off is cut at 30 s at 81,714 steps; it times out on stock as well. The factor 3 is a margin
      against load, not a guarantee.
    - Inside every attempt on a tree with `limited`, concept loses the reuse of its simp-premise work and its steps count
      towards N (section 3).
- D2. N = 100,000, the `int` configuration option `AoA_simplify_step_limit` of Isa-Mini.
  - The largest run measured that ended within 10 s has 41,788 steps; over `mathd_numbertheory_202` (82,873 steps) the
    margin is about 1.2. The margin covers what the corpus lacks (agent rules, `Smart_Split`, concept's steps).
  - AoA sees no step count. A cut at N falls back as a timeout does; it departs from stock only for a run of more than N
    steps that stock finishes within 10 s, of which the corpus has none.
- D3. Backstop = 3 × `Pre_Simproc.simplify_timeout_seconds` where the step bound is in force, 1 × otherwise; the 3 is a
  constant, not an option.
- D4. Two exports from generic_mksimps with `@{provide_feature}`, requested by Isa-Mini with `@{optional_feature}`:
  - `Raw_Simplifier.simp_loop_detection` at `bool Config.T`;
  - `Simp_Steps.limited` at `int -> (Proof.context -> thm) -> Proof.context -> thm option`.
  - The keys are these names and types (mksimps, 2026-12-28); committed in generic_mksimps (`eed0cae`), merged upwards
    layer by layer on the owner's approval; the shared tree has them only after daily moves.
  - `limited` is used only together with the config.
  - From generic_mksimps 170252d the option is a `string Config.T` under the key `Raw_Simplifier.loop_detection`, and
    the key above is no longer provided; S1 (section 8) moves the request to it, putting `"none"`.
  - Stages: neither — the shared tree's old behaviour; the config only — the detection off, the chains at 1 × (stock's
    behaviour; also the window after daily gets 170252d and before S1); both — D1 in full; with `catch_loop` as well —
    stage II (section 8); stock Isabelle — the stock chains.
- D5. The misfire on stateful simprocs is reported to generic_mksimps as a defect of the detection in its own right, with
  its probe cases as tests. mksimps takes it up under the owner's requirement: the detection must never act in a run that
  ends without it; it may miss loops instead. Stage I does not depend on the fix; stage II does.
- D6. Tests: the two failing tests keep their fixtures and goldens; new cases in section 5.
- D7. Both agent-facing texts that name a timeout get cause-neutral wordings (section 6).
- D8. Stage II, the owner's direction, re-derived 2026-12-29 under the detection the owner decided (section 8): where
  the tree provides the option and `catch_loop`, the two chains run under `"error"` and take `LOOP` as an unfinished
  attempt or stage; `COMPUTE` and `Obvious` run under `"skip"`. The owner left the shapes to the
  review: 「这些似乎都是实现相关的事项，需要我来决策吗？」.

## 3. What AoA relies on in `Simp_Steps.limited` (as its README documents it)

- `limited N f ctxt` gives `NONE` exactly when its own counter reached its bound, also when `f` caught `EXCEEDED`;
  otherwise `SOME` of `f`'s result, or `f`'s exception (`Timeout.TIMEOUT` included). Interrupts pass.
- Every simplifier step on the context it hands to `f` counts, steps in condition proofs and in nested calls included,
  except steps inside a `limited_alone` or `counting_alone` run, which count only on that run's own bound, which ends it.
- A nested `limited` with less room ends only its own run, and its caller goes on.
- Concept inside an attempt (concept B2, owner of the reasoner's work, 2026-12-28; read from the code, not measured): an
  open `Simp_Steps` counter makes `Concept_Type.outside_work` false throughout every `AUTO_SIMPLIFY` attempt on a tree
  with `limited` (stage II opens no counter in `split_race`). It acts only on concept facts, in theories that load
  Concept.
  - What concept proves does not change: under a counter it takes the run the counter must see.
  - Lost reuse: every simp call in the attempt takes its premises apart again instead of merging the work registered when
    the facts entered (`registered_work` gives `NONE`); a premised fact is brought into form with its premises held. The
    cost grows with premises × simp calls. Facts that enter outside the attempt are still registered.
  - Concept's steps count towards N (the selector Simpset's, and what the handler does for simp's premises), except those
    of its `limited_alone` runs (the condition solver), so an attempt close to N stops somewhat earlier.
  - Concept asks AoA for nothing else.

## 4. Isa-Mini changes (this zone)

- `library/proof.ML`, `SIMPLIFY_GOAL_AND_PREMISES(')` and the signature:
  - the parameter `timeout: Time.time option` becomes `attempt: (Proof.context -> thm) -> Proof.context -> thm`;
  - step 5 becomes `attempt do_clarsimp simp_ctxt`, with `do_clarsimp` simplifying on the context it is handed;
  - the plain Minilang `SIMPLIFY` command passes `I` and keeps the context's setting (`"none"` by default from 170252d);
  - the library gets no feature request, no new exception and no `Timeout`.
- `Agent/agent.ML`:
  - the two `@{optional_feature}` requests, looked up where used, in the theory of the context, as `get_package` in
    `library/concept_hooks.ML` (a provider may come later; so a scratch theory providing stand-ins tests the feature path);
  - the new option for N;
  - one exception meaning "this attempt does not end"; its name is settled in code review;
  - the attempt wrapper: on a context with the detection off, `Timeout.apply` with the backstop around `limited N` where
    both exports are present, or `Timeout.apply` with 1 × alone otherwise; it raises that exception on a timeout or on
    `NONE`;
  - `AUTO_SIMPLIFY`'s three nested handlers become one walk over a list of attempts; the last failure stays as it is. The
    list: the base attempt with system simplifiers, if the agent asked for them; the base attempt without them; the
    all-once attempt, only if some agent rule is not flagged (with none it would repeat its predecessor; leaving it out
    changes no result or notice and drops a repeated timeout on the failure path);
  - each attempt builds all of its stateful simprocs, targeted ones included (today `targeted_simprocs` is built once and
    its `remaining` list is shared, so a retry starts with targets an earlier attempt used up);
  - the fallback flags are derived from the attempt that succeeded, not listed by hand:
    `fell_back_nosys` = the agent asked for system simplifiers and the attempt runs without them;
    `fell_back_once` = the attempt is the all-once one;
  - text 2 of section 6, raised once at the end of the walk, once approved;
  - a helper giving a context with the detection off, the identity without the config export.
- `Agent/preprocess.ML`: each simplifying split stage is defined once — `auto`, and `ALLGOALS clarsimp`, each on
  `Smart_Split.add_smart_split` of the context with the detection off — and used both by `split_race` and by the
  `Method.setup` bodies of `aoa_split_auto` and `aoa_split_clarsimp`, so a replay runs what the race ran (D41).
  `aoa_split_custom`, `try_tac_timeout` and the 8 s stages are unchanged.
  - A record made before the change whose split stage ended only because a cycle was cut now fails its replay within the
    store's replay limits and costs one re-search; no migration.
- S1 and stage II: section 8.
- `IsaMini/AoA/model.py`: text 1 of section 6 once approved; the docstring of `Simplify_Fallback_Nosys_Msg` and the comment
  "system simplifiers disabled due to timeout" follow.
- `IsaMini/AoA/test.py`: the comment "(triggers timeout fallback)" follows.
- `IsaMini/AoA/docs/`: any description of the chains follows.
- Out of scope:
  - Minilang's `SIMP'`/`CRUSH`: plain Minilang commands that AoA does not reach (`CRUSH` is disabled); they keep the
    context's setting, as the plain `SIMPLIFY` command does.
  - `Looping_Simp.add_once_simprocs` in auto_sledgehammer: another zone.
  - `COMPUTE` and `Obvious` are taken into stage II (section 8, E4 and E7).

## 5. Tests

- `Simplify_stuck`, `Simplify_no_intro_bindings`: fixtures and goldens unchanged.
  - Step 0 passed (shared tree 033dd4e): scratch copies with only step 1.2 changed to `"use system simplifiers": False`
    equal the goldens byte for byte, step 1.3's `Obvious` included. So attempt 2 and step 1.3 hold on the patched tree.
  - Red on the shared tree until the config export reaches daily; then they must pass with no golden change.
  - On a tree with `limited`, `Simplify_stuck`'s step 1.2 becomes the step-bound trigger.
  - On stock Isabelle they already pass.
- New cases (fixtures and goldens need the owner's approval):
  - Fixture conventions: `consts` with lemmas closed by `sorry`; `setup ‹Config.put_global
    Pre_Simproc.simplify_timeout_seconds 2›` (backstop 6 s with `limited`); one fixture per test.
  - The `Rewrite` node prints with `show_warnings=True`, so the approved texts are pinned.
  - T1, the backstop trigger of attempt 1 → 2: `gf [simp]: g y = f (Suc y)`, agent rules `fg: f x = g x` and
    `ha: a = k a`, goal `P (f a)`. Probe: with system simplifiers a timeout with the detection on and off (the static check
    does not flag `fg`); without them `g a`. `ha` loops alone, so it goes through target selection (the stub answers `[0]`)
    and rewrites `a` inside the growing term; used up in attempt 1, it fires again in attempt 2, which builds its simprocs
    anew. Expected: `P (g (k a))` and the system-simplifiers notice (with simprocs shared across attempts: `P (g a)`).
  - T2, recurring term: agent rules `p: f x = g x`, `q: g x = h (f x)`, in two `Have` blocks with the conclusion `P (f a)`,
    each with its own `Rewrite`, one with and one without system simplifiers. Probe first which bound ends attempt 1.
    Expected: `h (f a)` in both, with both notices when system simplifiers were asked for, the once notice only otherwise.
  - T3, targeted simprocs: `consts a f g`, `h1: a = f a`, `h2: a = g a`, goal `P a`; rules given by name; the
    interaction stub (as in `Rewrite_Targeted`) answers `[0]`. Expected: stock's result with no fallback notice.
  - T3b, once-simprocs: `consts P a`, goal `P a`, the agent rules given as the propositions `a = a + 0` and `a = 0 + a`
    (each loops alone; proved in time from the library, which T3's `sorry` lemmas are not). Expected: stock's result,
    `P (0 + (a + 0))`, with no fallback notice.
  - T4, the entry (ML level, in the style of `Tests/Auto_Split_Option_Test.thy`): theory-level `[simp]` rules `p`, `q`, a
    goal above `preprocess_size_threshold` that contains `f a`. Asserts that `preprocess_split_recorded` returns and records
    the custom split; it takes about 16 s on green trees, since `split_race`'s time is fixed.
  - Stages: on today's shared tree (neither export) T2, T3, T3b and T4 are red, T1 green; at the config stage, with both
    exports, and on stock all are green.
  - Goldens: from an uncommitted stand-in run on the shared tree with `simp_loop_detection = false` declared for that run
    only; the committed fixtures never carry that line. The harness writes a missing golden on the first run, so the
    committed T2, T3 and T3b fixtures must not run on a tree with the detection on before their goldens exist. Step 4 is
    the first check of those goldens against the real fixtures.
  - Each new case is probed in its own fixture on the shared tree and on the stand-in before its golden is proposed: where a
    timeout is expected, attempt 1 must end in `TIMEOUT` (no interrupt, no breakdown). T4, before its file is proposed:
    it fails with the recurring-term error on the shared tree, and passes on the stand-in after both 8 s stages, with no
    interrupt.
- After `limited` reaches daily: read the `Rewrite` steps' times from `proof_oprs.yaml` once.
  - T1 takes at least its 6 s backstop: the 3 × branch, so `limited` wraps the attempts.
  - `Simplify_stuck`'s step 1.2 ends before its 30 s backstop (about 5 s expected): the step bound ended attempt 1.
  - Each alternative has a timer as its lower bound, so load cannot fake either reading. The measured time is reported as
    a check on D1's estimate only; nothing about timing goes into goldens.
- Stage II: section 8, "Tests and probes".

## 6. Agent-facing texts (the owner words them)

- "System simplifiers caused a timeout and were disabled for this step."
  - Must convey: with the system simplifiers the rewriting did not end, so they were disabled for this step; no claim about
    time.
  - Approved by the owner 2026-12-28: "With system simplifiers the rewriting did not finish (the rules may loop), so they
    were disabled for this step."
- "Simplification timed out. The rewriting rules may cause an infinite loop."
  - Reached after the last attempt, which can end by the step bound (and in stage II by the detection) before any timeout.
    Must convey: the simplification did not end; the rules may loop.
  - Approved by the owner 2026-12-28: "Simplification did not finish. The rewriting rules may cause an infinite loop."
- "Rewriting rules caused a loop; each rule was limited to fire at most once." stays.
- No old golden contains any of them; the goldens of T1 and T2 contain texts 1 and 3.
  - They exist before the texts are approved, so that no run on a tree with the detection on writes them (section 5).
  - Once text 1 is approved, its one line in each of the two goldens is changed by hand, and T1 and T2 are rerun on both
    stand-ins.

## 7. Order

1. Owner: approved D1–D5 (see section 2), the texts of section 6 and the new test files; D8 is the owner's direction,
   re-derived in section 8.
2. generic_mksimps zone: the two exports (committed, on daily since f4e21f3); the misfire fix and the decided detection
   (170252d), merged upwards, then daily (mksimps announces the move).
3. This zone: stage I (section 4) and section 5's new cases, then code review. It can land before 2: on a tree without the
   exports it is today's path. Checked by the whole `test_AoA.py` suite on today's shared tree against a baseline run on the
   same REPL just before the change: no failure beyond the baseline, and the two known red tests' output unchanged.
4. After the config export reaches daily: the whole suite on a REPL started on the new daily. The two old cases turn green;
   any other difference is a defect of section 4.
5. After `limited` reaches daily: the whole suite again, and the timing reading. A difference in a `Rewrite` that touches
   concept goes to the concept zone under section 3's caveat; any other difference is a defect of section 4.
6. After daily gets 170252d: S1 alone, checked by the whole suite on that daily (section 8, S2); then E4 (`COMPUTE`), which
   needs neither `W` nor `catch_loop`, may land as its own commit.
7. Stage II (section 8), never in S1's commit: code review, then the whole suite on the same daily against a baseline of
   stage I with S1 just before the change: no failure beyond it; any difference is a defect of the stage II change, or of
   the detection, which goes to generic_mksimps. Then section 8's probes. Where Concept is loaded, stage II needs concept
   at e36eca3 or later (O1); a release of stage II comes no earlier than one of concept with e36eca3.

## 8. S1 and stage II under the decided detection (re-derived 2026-12-29)

Reviewed in `aoa_simp_loop_review/stage2/` (`STAGE2_DRAFT.md`, `review_stage2_judge.md`, `SURVEY_loop_exposure.md`,
`O2_DECISION_fable.md`, `probes/Stage2_Criterion_Probe.thy`).

### 8.1 The detection the owner decided (generic_mksimps 170252d; README 1e4ed80, "Loop detection")

- The option `simp_loop_detection` is a `string Config.T`: `"none"` (the default, also `""`), `"skip"` (cut a cycle, error
  at a recurring term: what stage I was written against), `"error"`.
- `"error"`: both kinds of loop raise `Raw_Simplifier.LOOP` at once, also in calls started inside; no warning.
- `LOOP` is not a bound: `Simp_Steps.limited` passes it on and counts only the steps made. Code between the loop and the
  caller that catches every exception treats it as a failure of its own work and goes on.
- `Raw_Simplifier.catch_loop f g ()`: `f ()`, or `g ()` if `f ()` raises `LOOP`.
- A loop is reported only if no simproc or congruence procedure has given a rule since the search for the rule of the
  earlier step, no variable fixed since is in scope, and the terms agree in bound names; the once and targeted simprocs
  are not misjudged.
- The README's guarantee: a simplification that ends with `"none"` gives the same result with the other values, provided
  that within one call a procedure asked twice on the same arguments, with no rule given by a procedure in between,
  answers the same; except a caller that cuts a nested call off by a bound or a timeout and goes on.
- Exports: the option under the key `Raw_Simplifier.loop_detection` at `string Config.T` (the old key is no longer
  provided); `Raw_Simplifier.catch_loop`; `Simp_Steps.limited`.
- The daily move that brings 170252d turns the detection off for every simplifier call outside the chains (the old bool
  default is `true`, the new one `"none"`): on loops, `COMPUTE`, the plain Minilang commands and `Obvious` go from the cut
  to stock's behaviour, unless set; so does AoA's prove-in-time path (`pre_resolve_fact`'s search and the replay of its
  records in agent.ML; the edit-time validator `validate_prove_in_time` in agent_server.ML).
- The owner's assumption (2026-12-29), a general one: more quota never makes a system worse; a smaller quota never makes
  it suddenly better, and designs never count on that (「quota 越多一个系统的表现效果越好，quota 越小，系统的表现不会突然变好。
  即便实际上是可能的，在设计时我们也始终不考虑突然变好的情况，始终假设这条单调性质」).

### 8.2 S1: stage I on the new key

- S1. Request `Raw_Simplifier.loop_detection` at `string Config.T` in place of the bool key; `without_loop_detection` puts
  `"none"` (a theory or caller may set another value; the chains need the loop to run into their bounds);
  `bounded_attempt`'s condition stays (the option and `limited` both provided).
- S2. Landing: one commit, after daily has 170252d and before stage II, never in stage II's commit. Before it is pushed,
  the whole suite with S1 on a REPL on that daily, against `full_daily_f4e21f3.txt` (411/418): no failure beyond it.
  - A difference in a `Rewrite` step or in the entry's split points to S1 or the move; elsewhere to the default becoming
    `"none"` (`COMPUTE` and the plain commands are this zone's; `Obvious` is E7).
  - The window between the move and S1 is D4's "config only" stage (1 ×, stock's behaviour); no transition code. Landing
    before the move would bring the cut and the error back on f4e21f3.
- S3. Stage I's tests and goldens stay.

### 8.3 Stage II

- E1. One function in agent.ML, `W : (Proof.context -> thm option) -> Proof.context -> thm option`, named
  `detecting_loops` in code review, replaces `without_loop_detection` in the signature and in preprocess.ML. It sets the
  detection and catches `LOOP` in one place (the README's idiom):
  - `catch_loop` provided: `catch_loop (fn () => f (Config.put option "error" ctxt)) (K NONE) ()`;
  - otherwise: `f ctxt` (the option and `catch_loop` come together, from 170252d).
  - The function given to `W` forces its result inside (`SINGLE`, `Seq.hd`): a lazy sequence returned out of `W` would
    let `LOOP` escape later.
  - One setter, `put_loop_detection`, puts the wanted value where the option is provided: `"error"` with the catch for
    the chains, `"skip"` without it for E4 and E7.
- E2. `AUTO_SIMPLIFY`'s attempt: `Timeout.apply backstop (W (limited N f)) ctxt`; `NONE` gives `ATTEMPT_UNFINISHED`; the
  stock branch stays. The step bound and the backstop stay for the loops the detection does not report (growing terms,
  recursion through conditions, recurrence only in a nested call, loops through a procedure that gives a rule every
  round). Gain: a cycle or a recurring term ends the attempt at once instead of at N steps (about 4.5 s for `h8`) or at
  the backstop.
- E3. `split_race`: each simplifying stage is defined once as `fn ctxt => fn st => W (fn c => SINGLE (stage c) st) ctxt`,
  `stage c` being `auto_tac`, or `ALLGOALS clarsimp_tac`, on `Smart_Split.add_smart_split c`; the race calls it inside
  `try_tac_timeout`'s 8 s; `LOOP` makes the stage give `NONE`, so the race goes on as on a timeout. `aoa_split_auto` and
  `aoa_split_clarsimp` give the result as their only state, or no state, so a replay runs what the race ran (D41). No
  `Simp_Steps` counter is opened. Gain: up to 8 s per stage.
  - Stands after section 8.6's cost probe, at about 3% on runs that end (the owner, 2026-12-30: 「好，赞同」).
- E4. `COMPUTE` runs its simplification under `"skip"` (O2), put explicitly by agent.ML through one parameter, as
  `SIMPLIFY_GOAL_AND_PREMISES` takes `attempt`; the library gets no feature request; `simp_conv`'s handlers stay. It needs
  neither `catch_loop` nor `W`, so it may land as its own commit right after S1.
- E5. The one request stage II adds: `Raw_Simplifier.catch_loop` at `(unit -> thm option) -> (unit -> thm option) -> unit
  -> thm option` (the README's instance), used only in `W`.
- E6. Out of scope: `Looping_Simp.add_once_simprocs`; the plain Minilang commands keep the context's setting, and so
  does `prove_premise` (library/aux.ML, used by xOF).
- E7. `Obvious` (the owner, 2026-12-29: 「保持 skip」; the place: 「赞同在 Isa-Mini 里设」): the context that AoA's `HAMMER`
  hands to the prover (`Phi_Sledgehammer_Solver.auto`) runs under `"skip"` where the option is provided, and as it is
  where the option is absent. Every simplifier call inside `Obvious` then cuts a cycle instead of running into its
  timeout; a run that ends under `"none"` gives the same result; replays of recorded proofs run in the same context.
  auto_sledgehammer is not changed.
  - The value is put on the state's context for the search and the replay of the cached proof alike; the state that
    `HAMMER` gives has the context's own setting back (`Config.restore`), so `"skip"` does not reach later steps.
- E8. The prove-in-time path (8.1) runs under `"skip"` (a Fable agent, `stage2_impl/Q1_prove_in_time_fable.md`; the
  owner, 2026-12-29: 「批准」): `pre_resolve_fact`'s search, the replay of its record and the fallback search, and the
  edit-time validator, through one helper exported from `MINILANG_AGENT`, `prove_in_time_goal`.
  - The validator mirrors execution, so the two change in one commit.
  - The value goes on the context the proof runs on; only the proved theorem leaves it, so nothing is restored.
  - It needs only `put_loop_detection` (E4), not `catch_loop` or concept's version. Records need no migration.
- E9. generic_mksimps' option `simp_conditions_once` (on by default) keeps a condition's theorem or failure for the rest
  of a simplifier call; a simproc with a state must turn it off where it is added (its README, "What can change").
  AUTO_SIMPLIFY's extra simprocs have one (once-firing; targeted, each target used once).
  - `SIMPLIFY_GOAL_AND_PREMISES'` turns it off, with `Looping_Simp.without_conditions_once` (auto_sledgehammer
    af18eba), where it adds the extra simprocs, when there are any (the owner, 2027-01-02, in simp rec guard's session:
    「让 AoA Simplify 改在 proof.ML 那一行」).
  - The context with the option off is only the simplifier's; the state keeps the context's own setting.
- Cost: with the detection on, each rewrite step walks and hashes its redex once more and updates a table, the order of
  the eta conversion stock does at each term. Measured (checked): 170252d's code review (`loop_misfire/code_review/
  builds.txt`): 1,023-node traversal under Main's simpset, `"none"` 4.760 ms, `"error"` 4.788 ms, `"skip"` 4.775 ms; a
  7-step call 0.020 against 0.025 ms; its `result.json`: 1,000 steps on a 1,000-node term, 10.5 ms in place of 4.3 ms.
  The 7 heaviest corpus runs of section 5, step rate with the old detection on against off: 0.73-1.13, median 0.92.
  Step counts, so E2's verdict, do not change.

### 8.4 Risks (read from the code; scope: Pure and HOL as loaded by Main/Complex_Main, auto_sledgehammer, Isa-Mini,
concept, Performant_Isabelle_ML, Isabelle_RPC, Semantic_Embedding; the AFP entries of AoA's deployment are not surveyed,
and step 7's whole-suite run is the run check)

- R1. A nested call that loops and is cut off by its own bound or timeout while the outer work goes on: under `"error"`
  `LOOP` escapes it and the attempt fails (falls back); under `"skip"` the loop is cut there instead.
  - Without Concept: none found (every bound inside the chains is checked before its work starts, or is AoA's own).
  - With Concept: from concept e36eca3 its selector runs and its closings put `"skip"` on their own contexts
    (`put_selector_simpset`, `put_closing_simpset`; the latter also for `solver_context_of`, so for `within_bounds`);
    `counting_alone` bounds goals, not steps; `concept_match.ML` is no simplifier run. So none found either.
- R2. A procedure whose answer changes within one call (`concept_fact`'s answers depend on the room left in the counters
  and on earlier searches): ruled out by the owner's assumption (8.1); a run that ends under `"none"` only because a
  procedure answers no once the room has shrunk need not be kept. Left: concept B1's known gap (a question asked while a
  premise is being taken into its tables), which its counting change addresses. Without Concept: none found; the once
  and targeted simprocs keep the README's assumption.
- R3. Code that catches every exception swallows `LOOP` and goes on; found only around work that cannot loop or calls no
  simplifier, and in Concept. Not a regression.
- R4. `auto`'s `PARALLEL_ALLGOALS` (entry stage): `LOOP` from one subgoal is re-raised, the others are cancelled.

### 8.5 Decisions

- O1. The Concept gate in E1's one place, for `"error"` and `"skip"` alike; its only reason is R1 (the owner,
  2026-12-29: 「按这三点做，可以」). It goes when concept's bounded units put a value of their own on their contexts (the
  selector runs: concept A; the closings and searches: concept B1). Met by concept e36eca3 (2026-12-29, R1), so the gate
  is gone for both values; under the owner's assumption P2 is not needed.
- O2. `COMPUTE` under `"skip"`: the owner's suggestion, confirmed by a Fable agent with a neutral brief. On a cycle it
  gives the cut value at once, with the rest simplified, for `eval_conv` to work on; a recurring term gives a plain
  `ERROR`, which the existing handler maps to the identity; it keeps what `COMPUTE` gets on the shared tree today, minus
  the old misfires.

### 8.6 Tests and probes

- Stage II is checked by section 7, step 7 (the whole suite against stage I with S1 on the same daily); stage I's goldens
  stay.
- Done (shared tree f4e21f3, isabelle-mcp, `trace_case` of mksimps' Probe7): between the first step and the point where
  today's detection acts, no simproc gives a rule in the `h8` cycle under Complex_Main's simpset (64 simproc calls, 0
  rules) nor at T2's recurring term under Main's (10 calls, 0 rules) or a cleared simpset; so 170252d reports both.
- Once a tree has 170252d:
  - T1 and T4 have a timer floor (the 6 s backstop; two 8 s stages): T1 still ends by the backstop; T4 well under 16 s.
  - `Simplify_stuck` and T2 have the step bound as the alternative (about 4-5 s, about 1.3 s per T2 attempt): a reading
    of seconds means `LOOP` did not act; a `simp_trace` run then shows whether the detection fired.
  - Cost probe: on an idle machine, under nice and systemd-run, the Steps_Probe corpus (the runs that end) under `"none"`
    and `"error"`, interleaved and repeated, and 2-3 goals above `preprocess_size_threshold` through the split stages:
    identical results and step counts and no `LOOP` on a run that ends; the time ratio reported. Within the noise, E3
    stands; clearly larger, the numbers go to mksimps and the owner decides E3.
    - Done on cslh19, on a tree whose simplifier sources are daily 4f13b78's (`aoa_simp_loop_review/probes/cost/`).
      No corpus statement is above the threshold; the three split goals are conjunctions of the largest statements.
    - Runs that end (250 of the corpus, 6 of the split stages): identical results and step counts, no `LOOP`.
      `"error"` / `"none"`: corpus 1.03 (5.70 s / 5.52 s); split stages 1.00 and 1.01; noise between rounds 1.01-1.02.
    - Runs that reach the 10 s timeout (7): `"error"` reaches 0-16% fewer steps, median 5%.
    - E3 stands (the owner).
  - `COMPUTE`: a term under a theory-level `[simp]` cycle (the cut value with the rest simplified, well under 10 s) and a
    recurring term (the identity at once, then the value or "Computation failed").
