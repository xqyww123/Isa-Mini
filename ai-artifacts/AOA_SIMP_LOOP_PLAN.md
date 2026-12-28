# AoA's simplifier fallback chains and the simplifier's loop detection — plan

Status: 2026-12-28, two stages; stage I accepted by review round 3, stage II (D8) by round 4 as conditional.
Stage I and section 5's new cases implemented and passed code review (round 1, no re-review); the texts of section 6
approved and in place; uncommitted.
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
  - Stages: neither — today's behaviour; the config only — the detection off, the chains at 1 × (stock's behaviour); both —
    D1 in full; with the mode's export as well — stage II (D8); stock Isabelle — the stock chains.
- D5. The misfire on stateful simprocs is reported to generic_mksimps as a defect of the detection in its own right, with
  its probe cases as tests. mksimps takes it up under the owner's requirement: the detection must never act in a run that
  ends without it; it may miss loops instead. Stage I does not depend on the fix; stage II does.
- D6. Tests: the two failing tests keep their fixtures and goldens; new cases in section 5.
- D7. Both agent-facing texts that name a timeout get cause-neutral wordings (section 6).
- D8. Stage II, conditional on a mode that generic_mksimps may provide (requested 2026-12-28; whether and in what form is
  decided by the owner in that zone, together with the misfire fix).
  - Under the mode, in the two chains, a loop the detection finds acts on the open `Simp_Steps` counters as the endless
    run would, only at once: the attempt (stage) gives `NONE` and the chain moves on as on a timeout, unless the loop lies
    inside a nested bounded run with less room, which then alone gives `NONE` (section 3.1).
  - The detection is on in the chains again, with the mode set; the step bound and the backstop stay, for the loops the
    detection does not catch (growing terms, recursion through conditions, nested calls).
  - Requirements sent: the mode acts in both the cycle and the recurring-term case; no warning; the verdict is held by
    the counters, so `try` or `can` inside cannot lose it; it reaches Isa-Mini through the dispatcher as a value, not an
    exception (`capture` refuses exceptions); it comes with or after the misfire fix.
  - Its gain depends on that zone's decisions (`ai-artifacts/mksimps_2026-12-24/loop_misfire/PLAN.md`, sections 2 and 5;
    reviewed, not implemented, 2026-12-28):
    - the misfire fix: a loop is not reported if a simproc or congruence procedure gave a rule since the simplifier began
      to look for the rule of the earlier step; procedures only tried do not count. So the once and targeted simprocs are
      no longer misjudged, and of 24 sample cycles under the simpset of `Main` the 23 detected today stay detected;
    - the mode: in that plan as one `bool Config.T`, default false, exported the same way; whether it comes, its name and
      what it does without an open step bound are the owner's, undecided.
    Stage II is re-derived and re-probed once those decisions are made, with a short focused review before step 6.
  - Trade-off at the entry: in `split_race` the counter only carries the mode's verdict; its price is concept's held path
    on large-goal entries with premised concept facts (section 3); its gain is up to 16 s on a looping entry.
  - D8 changes the two chains only; whether other simplifier calls that AoA reaches take the mode is open (section 4) and
    not covered by the approval quoted.
  - Until the mode exists, stage I stays. If it is declined, stage I is final.

## 3. What AoA relies on in `Simp_Steps.limited` (as its README documents it)

- `limited N f ctxt` gives `NONE` exactly when its own counter reached its bound, also when `f` caught `EXCEEDED`;
  otherwise `SOME` of `f`'s result, or `f`'s exception (`Timeout.TIMEOUT` included). Interrupts pass.
- Every simplifier step on the context it hands to `f` counts, steps in condition proofs and in nested calls included,
  except steps inside a `limited_alone` or `counting_alone` run, which count only on that run's own bound, which ends it.
- A nested `limited` with less room ends only its own run, and its caller goes on.
- Concept inside an attempt (concept B2, owner of the reasoner's work, 2026-12-28; read from the code, not measured): an
  open `Simp_Steps` counter makes `Concept_Type.outside_work` false throughout every `AUTO_SIMPLIFY` attempt on a tree
  with `limited`, and in stage II also in `split_race`'s two stages and their replays. It acts only on concept facts, in
  theories that load Concept.
  - What concept proves does not change: under a counter it takes the run the counter must see.
  - Lost reuse: every simp call in the attempt takes its premises apart again instead of merging the work registered when
    the facts entered (`registered_work` gives `NONE`); a premised fact is brought into form with its premises held. The
    cost grows with premises × simp calls. Facts that enter outside the attempt are still registered.
  - Concept's steps count towards N (the selector Simpset's, and what the handler does for simp's premises), except those
    of its `limited_alone` runs (the condition solver), so an attempt close to N stops somewhat earlier.
  - Concept asks AoA for nothing else.

### 3.1 Stage II: what AoA would rely on in the mode (requested; not decided)

- The shape suggested to that zone, its choice: one switch exported at `bool Config.T`. Under it a cycle takes the path
  that the recurring term already takes inside a bounded run: the open `Simp_Steps` counters are filled as an endless run
  fills them (`charge (room + 1)`), nothing is cut, no warning is given. That zone's draft (§9) takes this form.
- Consequences, if that shape is taken:
  - the verdict is held by the counters, so `try` or `can` inside cannot lose it;
  - a loop inside a nested bounded run with less room ends only that run, and its caller goes on, as without the
    detection;
  - a loop inside nested work bounded only by time (a `Timeout` inside `try`) ends the attempt, where stock ends only that
    work: a `Timeout` scope is no `Simp_Steps` counter. No environment that runs AoA today has such work;
  - Isa-Mini needs no new kind of value: the switch, the config and `limited` are all it reads.
- Whatever shape that zone takes, AoA relies only on this:
  - D5's requirement holds;
  - under the mode, a loop the detection finds acts on the open counters as the endless run would, only at once: the open
    counter with the least room reaches its bound. So every run of `Simp_Steps.limited` gives what it gives without the
    detection, only sooner, unless a bound of another kind inside it (`Simp_Calls`, `Goal_Count`, a timeout) would have
    ended the loop first: then the whole run gives `NONE` (the `Timeout` case above is one of these).

## 4. Isa-Mini changes (this zone)

- `library/proof.ML`, `SIMPLIFY_GOAL_AND_PREMISES(')` and the signature:
  - the parameter `timeout: Time.time option` becomes `attempt: (Proof.context -> thm) -> Proof.context -> thm`;
  - step 5 becomes `attempt do_clarsimp simp_ctxt`, with `do_clarsimp` simplifying on the context it is handed;
  - the plain Minilang `SIMPLIFY` command passes `I` and keeps Isabelle's default behaviour (cut and warning);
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
- Stage II, once the mode exists (D8), a small change to the same places:
  - the helper that gives the chains' context sets the detection on with the mode where the mode's export exists, and is
    stage I's otherwise: the mode is set in one place;
  - `AUTO_SIMPLIFY`'s attempts stay inside `limited N` as in stage I;
  - `split_race` takes part only if the fixed detection acts in its stages (under the full simpset); otherwise it stays at
    stage I. If it takes part: each simplifying split stage stays one definition, shared by `split_race` and its
    `Method.setup` body, and becomes a function giving the stage's first result or `NONE`. It runs `limited` at the
    `thm option` instance around `fn ctxt' => SINGLE (stage ctxt') st` with the constant bound 10^9 (no counter is open at
    the entry or in a replay, so only a detected loop uses it up) and takes `Option.join`. `split_race` calls it inside
    `try_tac_timeout`'s 8 s; each method body gives the result as its only state, or no state; so a replay runs what the
    race ran. At the entry the mode matters only for cycles: a recurring term already uses up a bounded stage's counters.
    The concept zone is told, for information.
  - The requests stage II adds: the mode, in the form that zone decides; `Simp_Steps.limited` again, at
    `int -> (Proof.context -> thm option) -> Proof.context -> thm option option`, if `split_race` takes part.
  - Without the mode export, or on stock, stage I runs.
  - To weigh when re-deriving: concept B1 proposes that no task be forked while a `Simp_Steps` counter is open (not
    approved; its `parallel_inside_decision/DECISION.md`). Then `auto` in a split stage wrapped in `limited` runs its
    subgoals one after the other, which may take it past its 8 s on large goals.
- `IsaMini/AoA/model.py`: text 1 of section 6 once approved; the docstring of `Simplify_Fallback_Nosys_Msg` and the comment
  "system simplifiers disabled due to timeout" follow.
- `IsaMini/AoA/test.py`: the comment "(triggers timeout fallback)" follows.
- `IsaMini/AoA/docs/`: any description of the chains follows.
- Out of scope:
  - `COMPUTE`: `simp_conv` runs 10 s and maps `TIMEOUT` and `ERROR` to the identity, then `eval_conv` runs; a reflexive
    result gives "Computation failed", any other is noted as a fact. Whether it should end at a loop instead of the cut
    (the owner's question) depends on the mode and on what it does without an open step bound (both undecided, D8):
    under the planned misfire criterion loops under its full simpset stay detected; once the mode is decided, it is a
    small change here, for a Fable agent with a neutral brief then.
  - Minilang's `SIMP'`/`CRUSH`: plain Minilang commands that AoA does not reach (`CRUSH` is disabled); they keep Isabelle's
    behaviour, as the plain `SIMPLIFY` command does.
  - `Looping_Simp.add_once_simprocs` in auto_sledgehammer, which has the same exposure to the misfire: another zone; for the
    owner to place.
  - `Obvious`'s `auto`: in auto_sledgehammer (`hammer'`, a forked race in which errors already become a failure of that
    branch); whether it should end at a loop is for the owner to place, as above. Under the planned misfire criterion
    loops under its full simpset stay detected.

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
- Stage II, once the mode reaches daily: goldens and expectations unchanged. The readings below are predictions, to be
  re-probed once the misfire fix's criterion and the mode are decided: where the fixed detection acts may exclude the
  full simpset.
  - `Simplify_stuck`'s step 1.2 ends by the detection, well under a second: shows the mode acts in attempt 1 (only if the
    detection acts under the full simpset).
  - T2's attempts without system simplifiers end by the detection: shows the mode under a cleared simpset.
  - T1 still ends by the backstop (a growing term is not detected); T3 and T3b give stock's result (the misfire fix: the
    detection does not act where a stateful simproc is tried).
  - T4: one timed evaluation of its theory, read once; it shows only that the entry still ends (the mode matters there
    only for cycles).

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

1. Owner: approved D1–D5 (see section 2); D8's direction is the owner's proposal, its details reviewed in round 4; still
   to approve: the texts of section 6, the new test files.
2. generic_mksimps zone: the two exports (committed), the merges upwards, daily; later, if decided, the misfire fix and the
   mode of D8.
3. This zone: stage I (section 4) and section 5's new cases, then code review. It can land before 2: on a tree without the
   exports it is today's path. Checked by the whole `test_AoA.py` suite on today's shared tree against a baseline run on the
   same REPL just before the change: no failure beyond the baseline, and the two known red tests' output unchanged.
4. After the config export reaches daily: the whole suite on a REPL started on the new daily. The two old cases turn green;
   any other difference is a defect of section 4.
5. After `limited` reaches daily: the whole suite again, and the timing reading. A difference in a `Rewrite` that touches
   concept goes to the concept zone under section 3's caveat; any other difference is a defect of section 4.
6. Stage II, once the mode reaches daily and has been re-derived (D8): the change of section 4, code review, the whole
   suite on the new daily against a baseline on the same daily just before the change (which asks for no mode, so runs
   stage I): no difference; any difference is a defect of section 4's stage II change, or of the mode or the fix, which
   goes to generic_mksimps. Then the stage II readings of section 5.
