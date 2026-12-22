"""Exercise real edit cascades against an offline proof-state callback."""
import asyncio
from io import StringIO
from unittest.mock import AsyncMock, Mock

import pytest

from IsaMini.AoA import model as m


pytestmark = pytest.mark.asyncio
UNFOLD = {"operation": "Unfold", "targets": ["drop_i"]}


def have(name, *proof):
    return m.Have.gen_single({
        "name": name, "statement": {"english": "P", "conclusion": "P"},
        **({"proof": list(proof)} if proof else {})})


def reply(name, args):
    if name == "IsaMini.proof_opr":
        assert args[2][0] != "UNFOLD"
        return [], (1, (({}, {}, {}), "P", []), 1), (0, 0)
    if name == "IsaMini.decide_auto_intro":
        return False
    if name == "IsaMini.reset_state":
        return None
    if name == "IsaMini.potential_defs_of":
        assert args[1] == ["drop_i"]
        raise m.IsabelleError(["bad head ", "drop_i"], None)
    raise AssertionError(name)


async def tree():
    session = m.Session()
    goal = m.Goal(m.Context({}, {}, {}), m.IsaTerm.from_agent("P"))
    callback = AsyncMock(side_effect=reply)
    session.root = m.Root((goal.context, (goal, 1, [])), Mock(callback=callback))
    await session.root._refresh_me_alone(True)
    return session.root, callback


def render(root):
    buffer = StringIO()
    root.print(0, m.MyIO(buffer))
    return buffer.getvalue()


async def test_unfold_reverts_single_amend():
    root, _ = await tree()
    [first] = (await root.fill("1", [have("first")])).committed
    result = await root.amend(first.id, [m.Unfold.gen_single({"targets": ["drop_i"]})])
    assert isinstance(result.failure, m.CannotEdit_EvaluationFailed)
    assert result.failure.reason.reason == "bad head drop_i"
    assert not result.committed and root.locate_node(first.id) is first


async def test_nested_batch_failure_is_editable():
    root, callback = await tree()
    tail = {"operation": "Have", **have("tail").raw}
    first, second = (await root.fill("1", [have("first"), have("second", UNFOLD, tail)])).committed
    assert isinstance(second, m.StdBlock)
    failed, pending = second.sub_nodes
    assert isinstance(failed, m.Unfold)
    assert failed.status.status is m.EvaluationStatus.Status.FAILURE
    assert pending.status.status is m.EvaluationStatus.Status.CANCELLED
    assert pending._cancelled_by == failed.id
    assert "bad head drop_i" in render(root)
    root.session.age += 1
    callback.reset_mock()
    await failed._refresh_me_alone(False)
    callback.assert_awaited_once_with("IsaMini.potential_defs_of", (failed.ml_state.name, ["drop_i"]))
    assert getattr(failed, "fact_refs") is None
    assert not failed._first_time and failed.age == root.session.age
    result = await root.amend(failed.id, [have("a"), have("b")])
    assert len(result.committed) == 2
    assert second.sub_nodes == [*result.committed, pending]
    assert root.locate_node(first.id) is first
    assert pending.status.status is m.EvaluationStatus.Status.SUCCESS
    assert "bad head drop_i" not in render(root)


@pytest.mark.parametrize("at", [1, 2])
@pytest.mark.parametrize("failure", ["refresh", "reject", "insert"])
async def test_multi_amend_rollback_and_retry(at, failure):
    root, callback = await tree()
    parent = root.global_env
    nodes = (await parent.append([have("a"), have("b"), have("c")])).committed
    ids = [n.id for n in nodes]
    target = nodes[at]
    assert isinstance(target, m.StdBlock)
    worker = target.worker_handle = Mock(aclose=AsyncMock())
    new_worker = Mock(aclose=AsyncMock())
    children = parent.sub_nodes
    replacement = [have("x"), have("y")]
    if failure == "reject":
        result = await root.amend(target.id, [m.Obvious.gen_single({"facts": []}), have("y")])
        assert isinstance(result.failure, m.CannotEdit_NonDeclarative)
        assert result.committed == []
    else:
        error = RuntimeError()
        callback.reset_mock()
        if failure == "refresh":
            callback.side_effect = [error, RuntimeError()]
        else:
            def fail_intro(name, args):
                if name == "IsaMini.decide_auto_intro" and target not in children and len(children) >= 3:
                    return True
                if name == "IsaMini.proof_opr" and args[2][0] == "INTRO":
                    new = children[at]
                    assert isinstance(new, m.StdBlock)
                    new.worker_handle = new_worker
                    raise error
                return reply(name, args)
            callback.side_effect = fail_intro
        with pytest.raises(RuntimeError) as caught:
            await root.amend(target.id, replacement)
        callback.side_effect = reply
        assert caught.value is error
        assert callback.await_count >= 2
        if failure == "insert":
            new_worker.aclose.assert_awaited_once()
    assert parent.sub_nodes is children and children == nodes
    assert [n.id for n in children] == ids
    assert target.worker_handle is worker
    worker.aclose.assert_not_awaited()
    assert not root.session.auto_intro_nodes
    result = await root.amend(target.id, replacement)
    assert len(result.committed) == 2 and result.failure is None
    assert children == nodes[:at] + result.committed + nodes[at + 1:]
    worker.aclose.assert_awaited_once()


async def test_partial_commit_releases_old_worker():
    root, _ = await tree()
    [old] = (await root.global_env.append([have("old")])).committed
    assert isinstance(old, m.StdBlock)
    worker = old.worker_handle = Mock(aclose=AsyncMock())
    result = await root.amend(old.id, [have("new"), m.Obvious.gen_single({"facts": []})])
    assert isinstance(result.failure, m.CannotEdit_NonDeclarative)
    assert len(result.committed) == 1 and root.global_env.sub_nodes == result.committed
    worker.aclose.assert_awaited_once()


@pytest.mark.parametrize("error", [m.IsabelleInterrupt([], None), ConnectionResetError(), asyncio.CancelledError()])
async def test_stop_after_interrupted_definition_lookup(error):
    root, callback = await tree()
    [old] = (await root.fill("1", [have("old")])).committed

    def interrupt(name, args):
        if name == "IsaMini.potential_defs_of":
            raise error
        return reply(name, args)
    callback.side_effect = interrupt
    with pytest.raises(type(error)) as caught:
        await root.amend(old.id, [have("new", UNFOLD), have("next")])
    assert caught.value is error
    assert callback.await_args_list[-1].args[0] == "IsaMini.potential_defs_of"
    assert root.locate_node(old.id) is old


def split_reply(count, error=None):
    split = False

    def respond(name, args):
        nonlocal split
        if name == "IsaMini.schematic_variables_of":
            return [], []
        if name == "IsaMini.proof_opr":
            if args[2][0] == "SPLIT_CONJS2":
                split = True
                return [(1, count)], (1, (({}, {}, {}), "P", []), count), (0, 0)
            if split and error is not None:
                split = False
                assert args[2][0] == "SKIP"
                raise error
        return reply(name, args)

    return respond


@pytest.mark.parametrize("error", [m.IsabelleInterrupt([], None), RuntimeError()])
async def test_split_truncation_rolls_back_before_closing_sibling(error):
    root, callback = await tree()
    a, b = (await root.fill("1", [have("a"), have("b")])).committed
    assert isinstance(b, m.StdBlock) and b.parent is not None
    worker = b.worker_handle = Mock(aclose=AsyncMock())
    ops = [m.SplitConjs.gen_single({}), have("x")]
    if isinstance(error, m.IsabelleInterrupt):
        ops.reverse()
    callback.side_effect = split_reply(2, error)
    with pytest.raises(type(error)) as caught:
        await root.amend(a.id, ops)
    assert caught.value is error
    assert b.parent.sub_nodes == [a, b] and not b.parent.warnings
    assert b.worker_handle is worker
    worker.aclose.assert_not_awaited()
    if isinstance(error, m.IsabelleInterrupt):
        assert callback.await_args_list[-1].args[1][2][0] == "SKIP"


async def test_split_truncation_commits_only_prefix():
    root, callback = await tree()
    a, b = (await root.fill("1", [have("a"), have("b")])).committed
    assert isinstance(b, m.StdBlock) and b.parent is not None
    worker = b.worker_handle = Mock(aclose=AsyncMock())
    callback.side_effect = split_reply(2)
    ops = [m.SplitConjs.gen_single({}), have("x")]
    result = await root.amend(a.id, ops)
    [split] = result.committed
    assert isinstance(split, m.SplitConjs) and b.parent.sub_nodes == [split]
    assert isinstance(result.failure, m.CannotEdit_BlockClosed)
    assert not result.failure.is_error and result.failure.failed_index == 1
    assert result.failure.unapplied_oprs == ops[1:]
    assert len(b.parent.warnings) == 1
    worker.aclose.assert_awaited_once()


@pytest.mark.parametrize("error", [m.IsabelleInterrupt([], None), RuntimeError()])
async def test_regeneration_rollback_keeps_old_goals_and_workers(error):
    root, callback = await tree()
    callback.side_effect = split_reply(2)
    a, split = (await root.fill("1", [have("a"), m.SplitConjs.gen_single({})])).committed
    assert isinstance(split, m.SubgoalMaker)
    goals = split.sub_nodes.copy()
    assert isinstance(goals[0], m.GoalNode)
    worker = goals[0].worker_handle = Mock(aclose=AsyncMock())
    callback.side_effect = split_reply(3, error)
    with pytest.raises(type(error)):
        await root.amend(a.id, [have("x"), have("y")])
    assert split.sub_nodes == goals and not split.warnings
    assert split._closes_my_parent()
    worker.aclose.assert_not_awaited()

    callback.side_effect = split_reply(3)
    result = await root.amend(a.id, [have("x"), have("y")])
    assert len(result.committed) == 2 and result.failure is None
    assert len(split.sub_nodes) == 3 and len(split.warnings) == 1
    worker.aclose.assert_awaited_once()


@pytest.mark.parametrize("delete_case", [False, True])
async def test_insert_after_regeneration_keeps_shifted_split_worker(delete_case):
    root, callback = await tree()
    callback.side_effect = split_reply(2)
    old, split = (await root.fill("1", [have("old"), m.SplitConjs.gen_single({})])).committed
    assert isinstance(split, m.SubgoalMaker) and split.parent is not None
    parent = split.parent
    if delete_case:
        await root.delete([split.sub_nodes[1].id])
    goals = split.sub_nodes.copy()
    assert len(goals) == (1 if delete_case else 2) and isinstance(goals[0], m.GoalNode)
    worker = goals[0].worker_handle = Mock(aclose=AsyncMock())
    respond = split_reply(2 if delete_case else 3)
    error = RuntimeError() if delete_case else asyncio.CancelledError()

    def fail_insert(name, args):
        if name == "IsaMini.proof_opr" and old not in parent.sub_nodes and len(parent.sub_nodes) > 1:
            assert parent.sub_nodes[-1] is split and len(split.sub_nodes) == len(goals) + 1
            assert args[2][0] == "HAVE" and args[2][1][0] == "x"
            raise error
        return respond(name, args)

    callback.side_effect = fail_insert
    with pytest.raises(type(error)) as caught:
        await root.amend(old.id, [have("x"), have("y")])
    assert caught.value is error
    assert parent.sub_nodes == [old, split] and split.sub_nodes == goals
    assert not parent.warnings and not split.warnings
    assert goals[0].worker_handle is worker
    worker.aclose.assert_not_awaited()
