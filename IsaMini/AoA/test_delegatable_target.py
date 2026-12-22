"""Exercise the real subagent handler offline, stubbing only worker execution."""
from collections.abc import Callable
from unittest.mock import AsyncMock, Mock, patch

import pytest

from IsaMini.AoA import mcp_http_server as mcp, model as m, prompts
from IsaMini.AoA.driver_api import APIDriver
from IsaMini.AoA.language_model_driver import LMDriver

pytestmark = pytest.mark.asyncio
GOAL = m.Goal(m.Context({}, {}, {}), m.IsaTerm.from_agent("P"))
OK = m.EvaluationStatus.Success(0.0)
YIELD = m.WorkerYield("could_not_prove")


def child[N: m.Node](parent, cls: Callable[..., N], *args, pending=True) -> N:
    if isinstance(parent, m.Root):
        local = "" if parent.num_goals == 1 else f"goal{len(parent.sub_nodes)}"
    else:
        local = str(len(parent.sub_nodes) + 1)
    node = cls(m.NodeConfig(local, parent.ml_state, parent), *args)
    if isinstance(parent, m.Root):
        node.id = local
    parent.sub_nodes.append(node)
    node.status = OK
    if isinstance(node, m.StdBlock):
        state = node._state_before_ending_
        state._initialized = True
        state.leading_goal = GOAL if pending else None
    return node


def tree(driver: Callable[[], m.Session] = LMDriver, *, num_goals=1):
    s = driver()
    s.root = m.Root((GOAL.context, (GOAL, 1, [])), Mock())
    s.root.trace_to_isabelle = AsyncMock()
    s.root.num_goals = num_goals
    s.root.status = s.root.global_env.status = OK
    return s, child(s.root, m.GoalNode, num_goals == 1, True)


def have(parent, **kwargs):
    return child(parent, m.Have, {"name": "h", "statement": {"english": "P", "conclusion": "P"}}, **kwargs)


def split_conjs(parent):
    split = child(parent, m.SplitConjs, "")
    split._opened_closing_block = True
    split._opened_count = 2
    for _ in range(split._opened_count):
        child(split, m.GoalNode, False, True)
    return split


async def outline(s, committed=None):
    if committed is None:
        text, _ = await prompts.deleted_steps_message(["1"], s.root, s)
    else:
        edit = m.EditOutcome(m.EditOperation.FILL, [committed])
        text, _ = await prompts.edit_message(s.root, edit, s)
    assert s.root.trace_to_isabelle.await_args.args[0].endswith(
        text.split("Outline:\n")[1].split("Congratulations!")[0].rstrip())
    assert_plain_fills(text)
    return text


def pending(text):
    return [line.strip() for line in text.splitlines() if line.strip().startswith("Unfinished Proof")]


def assert_plain_fills(text):
    assert "delegatable_target" not in text
    for line in pending(text):
        assert "delegate" not in line and "subagent" not in line


async def dispatch(s, step, expected):
    """Check the exact target or a specific refusal before any worker starts."""
    with patch.object(mcp, "_run_worker_on", return_value=YIELD) as start:
        msg, error = await mcp._subagent_tool_logic(s, {"step_id": step})
        if isinstance(expected, str):
            assert error and expected in msg, (step, msg)
            start.assert_not_called()
        else:
            assert not error, (step, msg)
            start.assert_awaited_once_with(s, expected, "", [])
            shown = s._display_id(expected.id)
            assert msg.startswith("Instead of step") == (step != shown)
            if step != shown:
                assert f"Instead of step {step}, the sub-agent is working on step {shown}." in msg
            assert_plain_fills(msg)
            assert "Overall:\n" in msg
        return msg


async def test_root_goals_and_worker_scope():
    single, _ = tree()
    await dispatch(single, "1", "whole goal")
    await dispatch(single, "bad", "No step")

    main, first = tree(num_goals=2)
    second = child(main.root, m.GoalNode, False, True)
    child(second, m.Intro, "")
    await dispatch(main, "goal1.1", first)
    await dispatch(main, "goal2", second)
    await dispatch(main, "goal2.2", second)
    await dispatch(main, "goal2.1", "whole goal")
    await dispatch(main, "goal2.3", "No step")

    worker = LMDriver(parent=main, role=m.Role_Worker(target=first))
    worker.root = main.root
    assert worker._resolve_display_id("1") == "goal1.1"
    await dispatch(worker, "1", "whole goal")
    await dispatch(worker, "goal2.2", "No step")
    assert worker._subagent_target_error(second) == "outside"
    nested = have(first)
    await dispatch(worker, "1.1", nested)
    worker.SUBAGENT_NESTING_DEPTH = 1
    await dispatch(worker, "1.1", "too deeply nested")


async def test_split_conjs_and_nested_lemma():
    s, top = tree()
    split = split_conjs(top)
    left, right = split.sub_nodes
    await dispatch(s, "1", "whole goal")
    await dispatch(s, "1.1.1", left)
    await dispatch(s, "1.2", right)
    lemma = have(left)
    await dispatch(s, "1.1.1", lemma)
    await dispatch(s, "1.1.1.1", lemma)
    await dispatch(s, "1.1.2", left)

    worker = LMDriver(parent=s, role=m.Role_Worker(target=left))
    worker.root = s.root
    await dispatch(worker, "2", "whole goal")
    await dispatch(worker, "1.1", lemma)
    assert worker._subagent_target_error(right) == "outside"


async def test_worker_cannot_redelegate_own_failed_obvious_or_enclosing_lemma():
    parent, top = tree()
    lemma = have(top)
    left, _ = split_conjs(lemma).sub_nodes
    failed = child(left, m.Obvious, {"facts": []})
    failed.status = m.EVALUATION_NOT_YET
    await dispatch(parent, failed.id, left)
    worker = LMDriver(parent=parent, role=m.Role_Worker(target=left))
    worker.root = parent.root
    await dispatch(worker, "1", "whole goal")
    assert worker._subagent_target_error(lemma) == "outside"


@pytest.mark.parametrize("cls", [m.CaseSplit, m.Induction])
async def test_named_cases_only_after_expansion(cls):
    s, top = tree()
    split = child(top, cls, {"target_isabelle_term": "xs", "variables": []})
    nil = child(split, m.GoalNode, False, True)
    nil._reset_local_step("Nil")
    await dispatch(s, "1.Nil", "whole goal")
    await dispatch(s, "1.Nil.1", "whole goal")
    cons = child(split, m.GoalNode, False, True)
    cons._reset_local_step("Cons")
    await dispatch(s, "1.Nil", nil)
    await dispatch(s, "1.Cons.1", cons)
    await dispatch(s, "1.Cons", cons)
    await dispatch(s, "1", "whole goal")


async def test_failed_obvious_targets_branch_but_other_steps_use_enclosing_have():
    s, top = tree()
    lemma = have(top)
    split = split_conjs(lemma)
    branch, other = split.sub_nodes
    intro = child(branch, m.Intro, "")
    failed = child(branch, m.Obvious, {"facts": []})
    failed.status = m.EVALUATION_NOT_YET
    failed._subgoal_level = m._SUBAGENT_HINT_DEPTH
    child(other, m.Obvious, {"facts": []})
    s._subagent_extstep_bypass.add("1")
    text = await outline(s)
    assert f"This goal is deep. Consider calling `subagent` with step {branch.id}\n" in text
    assert "This goal is deep" not in await outline(s)
    assert s._subagent_extstep_bypass == {"1"}
    await dispatch(s, failed.id, branch)
    await dispatch(s, intro.id, lemma)
    await dispatch(s, other.sub_nodes[0].id, lemma)
    await dispatch(s, split.id, lemma)

    define = child(top, m.Define, {"name": "f", "equations": ["f x = x"]})
    define._deferred_block_opened = True
    obligation = child(define, m.GoalNode, False, True)
    await dispatch(s, obligation.id + ".1", define)


async def test_branch_rechecks_status_and_overlap_and_resumes_owner():
    s, top = tree()
    left, right = split_conjs(top).sub_nodes
    for status, reason in [(m.EVALUATION_NOT_YET, "operation failed"),
                           (m.EVALUATION_CACNCELLED, "cancelled"), (OK, "already proved")]:
        left.status = status
        left._state_before_ending_.leading_goal = None
        await dispatch(s, left.id, reason)
    left._state_before_ending_.leading_goal = GOAL
    await dispatch(s, left.id, left)
    lemma = have(left)
    lemma.worker_handle = Mock(session=s, target=lemma)
    await dispatch(s, left.id, "overlaps")
    await dispatch(s, right.id, right)
    lemma.worker_handle = None
    handle = Mock(session=s, target=left, run_until_yield=AsyncMock(return_value=YIELD))
    left.worker_handle = handle
    await dispatch(s, lemma.id, "overlaps")
    await dispatch(s, right.id, right)
    handle.resolve_resume.assert_not_called()
    with patch.object(mcp, "_run_worker_on") as start:
        for step in (left.id, left.id + ".2"):
            msg, error = await mcp._subagent_tool_logic(s, {"step_id": step})
            assert not error and "Overall:" in msg
            assert_plain_fills(msg)
        start.assert_not_called()
    assert handle.run_until_yield.await_count == handle.resolve_resume.call_count == 2


async def test_api_recall_quickview_and_overall_have_plain_fill_instructions(tmp_path):
    with patch("tempfile.mkdtemp", return_value=str(tmp_path)):
        s, first = tree(lambda: APIDriver(provider=Mock()), num_goals=2)
    second = child(s.root, m.GoalNode, False, True)
    child(second, m.Intro, "")
    s.refresh_YAML()
    initial = (tmp_path / "proof.yaml").read_text(encoding="utf-8")
    assert pending(initial) == [
        "Unfinished Proof! Call command `edit` with action `fill` and target step `goal1.1` "
        "to provide the proof.",
        "Unfinished Proof! Call command `edit` with action `fill` and target step `goal2.2` "
        "to provide the proof for the following goal."]
    text, error = await mcp._read_tool_logic(s, {"line": 1, "step_id": [], "range": 100})
    assert not error and text.split("\n", 1)[1] == initial
    assert_plain_fills(text)
    lemma = have(first)
    for step in (lemma.id, "goal1.1.1"):
        text, error = await mcp._read_tool_logic(s, {"step_id": [step]})
        assert not error and "pending proof goal:" in text
        assert_plain_fills(text)
    assert "Step 'goal1.1.1' is a filling slot." in text
    assert not s.showed_fill_hint
    assert pending(await outline(s, lemma))[0] == (
        "Unfinished Proof. Call command `edit` with action `fill` and target step `goal1.1.1`")
    short = "Unfinished Proof. Fill step `goal1.1.1`"
    assert pending(await outline(s))[0] == short
    assert short in pending(await dispatch(s, lemma.id, lemma))


async def test_api_paused_recall_masks_old_hints_without_refresh(tmp_path):
    with patch("tempfile.mkdtemp", return_value=str(tmp_path)):
        s, top = tree(lambda: APIDriver(provider=Mock()))
    lemma = have(top)
    failed = child(lemma, m.Obvious, {"facts": []})
    failed.status = m.EVALUATION_NOT_YET
    failed._subgoal_level = m._SUBAGENT_HINT_DEPTH
    lemma.worker_handle = Mock(session=s, target=lemma)
    text, error = await mcp._read_tool_logic(s, {})
    assert "to resume it" in text
    assert not error and "This goal is deep" in text
    assert_plain_fills(text)
    snapshot = (tmp_path / "proof.yaml").read_text(encoding="utf-8")
    s._nf_pending_interaction = m.Interaction_DifficultyEvaluation(lemma, "stuck")
    with patch.object(s, "refresh_YAML") as refresh:
        for args in ({}, {"line": 1, "range": 100}, {"step_id": [lemma.id]}):
            masked, error = await mcp._read_tool_logic(s, args)
            assert not error and "subagent" not in masked and "This goal is deep" not in masked
            assert "target step `1.1`" in masked
            assert "A sub-agent is suspended on this step." in masked and "to resume it" not in masked
            if "step_id" not in args:
                assert masked.splitlines()[0] == text.splitlines()[0]
                assert len(masked.splitlines()) == len(text.splitlines())
        refresh.assert_not_called()
    assert (tmp_path / "proof.yaml").read_text(encoding="utf-8") == snapshot
    s._nf_pending_interaction = None
    assert await mcp._read_tool_logic(s, {}) == (text, False)


@pytest.mark.parametrize("worker", [False, True])
async def test_interaction_prompt_before_pending_suppresses_dispatch(worker):
    s, top = tree()
    if worker:
        target = have(top)
        parent = s
        s = LMDriver(parent=parent, role=m.Role_Worker(target=target))
        s.root = parent.root
        lemma = have(target)
        interaction = m.Interaction_StruggleCheckpoint(target, 2, 10, 1)
    else:
        lemma = have(top)
        interaction = m.Interaction_DifficultyEvaluation(lemma, "stuck")
    failed = child(lemma, m.Obvious, {"facts": []})
    failed.status = m.EVALUATION_NOT_YET
    failed._subgoal_level = s.proof_scope_root._subgoal_level + m._SUBAGENT_HINT_DEPTH
    assert s.pending_interaction is None
    lemma.worker_handle = Mock(session=s, target=lemma)
    text = await interaction._render_prompt()
    assert "A sub-agent is suspended on this step." in text and "to resume it" not in text
    assert pending(text) and "step `1.1`" in text
    assert "This goal is deep" not in text and "subagent" not in text
    assert "This goal is deep" in await outline(s)


@pytest.mark.parametrize("nested", [False, True])
async def test_parked_branch_resumes_after_sibling_deletion(nested):
    s, top = tree()
    parent = have(top) if nested else top
    split = split_conjs(parent)
    left, right = split.sub_nodes
    handle = Mock(session=s, target=left, run_until_yield=AsyncMock(return_value=YIELD))
    left.worker_handle = handle
    s.age += 1
    with patch.object(left, "_refresh_me_alone", new_callable=AsyncMock), \
            patch.object(m.StdBlock, "_refresh_footer", return_value=None):
        assert await s.root.delete([right.id]) == []
    assert split.sub_nodes == [left]
    assert "to resume it" in await outline(s)
    with patch.object(mcp, "_run_worker_on") as start:
        for step in (left.id, left.id + ".1"):
            _, error = await mcp._subagent_tool_logic(s, {"step_id": step})
            assert not error
        start.assert_not_called()
    assert handle.run_until_yield.await_count == handle.resolve_resume.call_count == 2
    left.worker_handle = None
    await dispatch(s, left.id, parent if nested else "whole goal")
