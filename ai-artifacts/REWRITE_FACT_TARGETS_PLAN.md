# Rewrite: looping-rule targets land on the wrong fact — plan

Status: 2026-12-29. Bug confirmed by a run (`ai-artifacts/fact_targets_bug/`). Plan accepted by review
(`ai-artifacts/fact_targets_review/review_plan_judge.md`: met after its fixes, now folded in; no re-review; no item for
the owner). Implemented; code review passed (`review_code_judge.md` there; its one test point applied; no re-review).
Verified on daily 80513d3 with S1 of AOA_SIMP_LOOP_PLAN: the pytest cases red before and green after; the whole model
suite 412/418, the 6 failures those of the f4e21f3 baseline; the FTB cases now equal their controls.

## Root cause

- `Rewrite._refresh_me_alone` (IsaMini/AoA/model.py) sends `check_looping_rules` only the `IsabelleFact_Presented`
  facts of `self.using` (list `presented`).
- ML (`check_looping_rules`, Agent/agent_server.ML) returns each `fact_idx` as a position in that sent list
  (`map_index`).
- `Interaction_SelectRewriteTargets.answer` returns `(fact_idx, terms)` unchanged.
- `_refresh_me_alone` stores `fact_targets[fact_idx]` in a list indexed by position in `self.using`;
  `Rewrite.the_operation` and `worker_lemmas._references` read it by that position.
- After `_filter_unfound` / `_filter_unprovable`, the only non-Presented facts in `using` are propositions proved in
  time (`IsabelleFact_ProveInTime`).
- So the targets chosen for a looping rule land on `using[r]`, r being the rule's position among the presented facts.
  When propositions come before the rule, that is an earlier fact: a proposition or an unrelated named rule. That fact
  is limited to the rule's subterms, or dropped on an empty answer, while the rule goes to SIMPLIFY whole (as a
  once-simproc).
- No warning is produced; only the resulting goal is wrong.
- The comment of commit b349d18 aligned `display_names` with `fact_names` but not the write into `fact_targets`.

## Evidence

- Reproduced in `ai-artifacts/fact_targets_bug/` (`run_ftb.py`, `FTB_*.out.yml`; a runner that registers the cases at
  run time, nothing under `Tests/` touched).
- Goal `P (b + 0) a`, `using` = [proposition `b + 0 = b`, `h1: a = f a`]: the answer "select" gives `P (b + 0) (f a)`,
  the answer "drop" gives `P (b + 0) (f a)`.
- The same facts with `h1` first give `P b (f a)` and `P b a`, the intended results.

## Fix (IsaMini/AoA/model.py and worker_lemmas.py)

- The writer, in `Rewrite._refresh_me_alone`:
  - `presented = [(i, f) for i, f in enumerate(self.using) if isinstance(f, IsabelleFact_Presented)]`;
  - `fact_names` and `display_names` take `f` from the pairs; both still come from the same filtered sequence;
  - the write is `fact_targets[presented[fact_idx][0]] = selected_terms`;
  - the guard `if fact_idx < len(fact_targets)` goes: ML indexes the sent list by construction;
  - the comment says: `fact_idx` indexes the lists sent; `presented` keeps each fact's position in `using`, which
    `fact_targets` follows.
- One reader, a Rewrite method named after the existing local of `the_operation`:
  `_facts_with_targets() -> list[tuple[IsabelleFact, list[lambda_term] | None]]`, the facts of `using` paired with their
  targets by `zip`, without those the agent dropped (targets `[]`).
  - `the_operation` takes `facts_with_targets = self._facts_with_targets()`; its `using` local stays for
    `_unfound_failure`.
  - `worker_lemmas._references` yields the facts of `node._facts_with_targets()`.
  - So the duplicated "dropped rule" filter and the dead guards `i < len(fact_targets)` go: once written,
    `fact_targets` is as long as `using` (`refresh_facts` replaces in place).
- `Interaction_SelectRewriteTargets.prompt`: only the unreachable fallback `else f"rule {fact_idx}"` goes, for the same
  reason as the writer's guard; no reachable text changes.
- No change to ML or to any agent-facing text.

## Other users (scanned with /usr/bin/grep -rnI over contrib/Isa-Mini)

- `Rewrite._facts_with_targets`: the one reader, with two callers, `Rewrite.the_operation` and
  `worker_lemmas._references`. Today `_references` offers a dropped looping rule as a worker lemma and holds back an
  innocent named rule that took the empty answer; the fix corrects both.
- `InferenceRule._autoconvert_to_rewrite`: calls `check_looping_rules` with one name and tests only truthiness; not
  affected.
- `Interaction_SelectRewriteTargets.prompt`: indexes `display_names`, already aligned.
- `test_rewrite_premises.py`: drives `Rewrite._refresh_me_alone` offline through the rewritten lines; hosts the new test.
- `Test/Agent_Rewrite_Premises_Test.thy`: direct one-name calls; not affected.
- `fact_targets` has no other reader or writer (nothing packs or persists it; replay uses the SIMPLIFY op stream).

## New test (offline, in `IsaMini/AoA/test_rewrite_premises.py`; no new file, no golden)

- The builder `rewrite()` gets an optional keyword for the fetched facts (default: the single `wrap`, with the raw
  `using` to match) and sets `state.validate_prove_in_time = AsyncMock(return_value=[None])`.
- One case, parametrized over the answers `[0]` and `[]`:
  - fetched facts `[pit, wrap]`, `pit = m.IsabelleFact_ProveInTime(m.IsaTerm.from_agent("b + 0 = b"), "P__I__T__0")`;
  - the callback replies `[(0, "<pretty>", [("t", raw)])]`;
  - `session.launch_interaction` is a stub that, as `Session.launch_interaction` does, renders the prompt and then
    returns `await interaction.answer(m.AnswerIndexes(indexes=answer))`;
  - run by `asyncio.run(node._refresh_me_alone(False))`.
- Assertions:
  - the prompt does not name the proposition (the twin reader of the same index, the display name; no wording pinned);
  - the callback received only `["Test.wrap"]` (why the indexes shift);
  - the SIMPLIFY payload (`node._execute_opr.await_args.args[1].arg[0]`) is `[(pit.pack(), None), (wrap.pack(), [raw])]`
    for `[0]` and `[(pit.pack(), None)]` for `[]`;
  - `list(worker_lemmas._references(node))` is `[pit, wrap]` for `[0]` and `[pit]` for `[]`;
  - `node.fact_targets` is not asserted (internal; the payload covers it).
- Red before the fix: the current code gives `[(pit, [raw]), (wrap, None)]` and `[(wrap, None)]`; with `[]`,
  `_references` gives `[wrap]`.
- The module docstring widens to the target mapping.

## Verification

- From `contrib/Isa-Mini`: `/home/qiyuan/Current/MLML/.venv/bin/python -m pytest -q IsaMini/AoA/test_rewrite_premises.py
  IsaMini/AoA/test_worker_lemmas.py`, before the fix (the new cases fail, the old ones pass) and after it (all pass).
- One runner run on a REPL of this session: `run_ftb.py -f FTB_,Rewrite,Simplify` (output to a file): the
  proposition-first FTB cases equal the `h1`-first controls (`P b (f a)`, `P b a`); no golden diff in the Rewrite and
  Simplify model tests. No `.ML` changes, so no REPL restart.
- No existing model test puts a non-Presented fact before a Presented one in a Rewrite `using` (the judge checked every
  `Rewrite.gen_single` in test.py), so the fix changes no golden.

## Risks

- Behaviour changes only where a proposition precedes a named looping rule: the rule gets its targets or is dropped as
  answered, and the fact that wrongly took them (a proposition or another named rule) is used whole again.
- Cached proofs replay their recorded SIMPLIFY ops unchanged; new runs of affected steps produce different ops.

## Out of scope (noted, unchanged)

- With several looping rules, `Interaction_SelectRewriteTargets.answer` applies one `indexes` list to every rule (its
  own comment says it is temporary).
- Propositions are never sent to `check_looping_rules`; a looping proposition fires once via a once-simproc
  (`Simplify_stateful_once`), by design.
