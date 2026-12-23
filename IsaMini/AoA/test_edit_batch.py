"""The ordered edit envelope goes through the normal tool channel."""
import asyncio
import copy
from unittest.mock import AsyncMock, Mock

import pytest
from jsonschema import Draft202012Validator

from IsaMini.AoA import mcp_http_server as mcp, model
from IsaMini.AoA.test_edit_input import obvious, split
from IsaMini.AoA.test_session_quit import make_session
from IsaMini.AoA.test_mcp_transport import ERAS, served, wire


def fill(step, *ops):
    return dict(action="fill", target_step=step, proof_operations=list(ops) or [obvious()])


@pytest.fixture
def session(monkeypatch):
    s = make_session()
    s._owned_tasks = set()
    s._session_edit_count = 0
    s._depth_limit_exceeded = False
    s.warnings = []
    s.auto_intro_nodes = []
    s.root = Mock()
    s.root.locate_node_or_slot.side_effect = lambda step: model.Resolved_Slot(s.root, step)
    committed = Mock()
    committed.parent = s.root
    s.root.fill = AsyncMock(return_value=model.EditOutcome(
        operation=model.EditOperation.FILL, committed=[committed]))
    s.root.amend = AsyncMock(return_value=s.root.fill.return_value)
    s.root.insert_before = AsyncMock(return_value=s.root.fill.return_value)
    s._edit_verdict = Mock(return_value=(model.EditVerdict.OK, None))
    s.proof_scope_unfinished_nodes = Mock(return_value={s.root})
    s.newly_completed_topmost = Mock(return_value=[])
    s.refresh_YAML = Mock()
    s.log_proof_tree_snapshot = Mock()
    s.interrupt = AsyncMock()
    s.log_budget_exhausted = Mock()
    monkeypatch.setattr(mcp.P, "_write_quickview", AsyncMock())
    return s


async def execute(s, args):
    return await mcp.ToolExecutor(s, count_on_dispatch=True).execute("edit", args)


@pytest.mark.asyncio
async def test_one_receipt_with_partial_failed_and_skipped(session):
    branch = split()
    branch["proofs"][1]["body"] = [{}]
    edits = [fill("1"), fill("2", branch), fill("3", {}), fill("4")]
    original = copy.deepcopy(edits)
    reply, failed = await execute(session, {"edits": edits})
    assert not failed and original == edits
    assert [a.args[0] for a in session.root.fill.await_args_list] == ["1", "2", "4"]
    assert "[2] fill 2 — partial" in reply
    assert "edits[1].proof_operations[0].proofs[1].body[0]" in reply
    assert "[3] fill 3 — failed" in reply and "[4] fill 4 — applied" in reply
    assert reply.count("Outline:") == 1
    mcp.P._write_quickview.assert_awaited_once()
    session.root.reset.assert_called_once()
    assert session._session_edit_count == 3 and session.total_tool_calls == 1
    assert len([x for x in session.logged if x[0] in ("call", "response")]) == 2


@pytest.mark.asyncio
async def test_existing_target_replaced_and_new_target_created(session):
    old, new = Mock(), Mock()
    def resolve(step):
        if step == "new" and not session.root.amend.await_count:
            raise model.NodeNotFound(step)
        return model.Resolved_Node(old if not session.root.amend.await_count else new)
    session.root.locate_node_or_slot.side_effect = resolve
    change = dict(fill("1"), action="amend")
    reply, failed = await execute(session, {"edits": [
        change, change, dict(fill("new"), action="insert_before")]})
    assert not failed and "skipped (target changed)" in reply
    session.root.amend.assert_awaited_once()
    session.root.insert_before.assert_awaited_once()


@pytest.mark.asyncio
async def test_recheck_edit_permission(session):
    session._edit_verdict.side_effect = [(model.EditVerdict.OUT_OF_SCOPE, None),
                                         (model.EditVerdict.OK, None)]
    reply, failed = await execute(session, {"edits": [fill("1"), fill("2")]})
    assert not failed and "outside the goal" in reply
    assert session.root.fill.await_args.args[0] == "2"


@pytest.mark.asyncio
async def test_last_reserved_slot_covers_entire_call(session):
    session.max_tool_calls = 1
    _, failed = await execute(session, {"edits": [fill("1"), fill("2")]})
    assert not failed and session.root.fill.await_count == 2
    assert session.total_tool_calls == 1 and session.quit_info is None


@pytest.mark.asyncio
async def test_amend_empty_slot_checks_parked_worker(session):
    del session._edit_verdict
    node = Mock(spec=model.StdBlock, id="goal1.1")
    node.parent = session.root
    node.worker_handle = Mock(target=node)
    def locate(step):
        if step == node.id:
            return node
        raise model.NodeNotFound(step)
    session.root.locate_node.side_effect = locate
    slot = fill("goal1.1.1")
    reply, failed = await execute(session, {"edits": [slot, dict(slot, action="amend")]})
    assert failed and reply.count("Cannot") == 2
    session.root.fill.assert_not_awaited()
    session.root.amend.assert_not_awaited()
    assert session._edit_verdict(node.id, "amend") == (model.EditVerdict.OK, None)


@pytest.mark.asyncio
async def test_completion_on_rollback(session):
    session.root.fill.return_value = model.EditOutcome(model.EditOperation.FILL)
    session.proof_scope_unfinished_nodes.return_value = set()
    reply, _ = await execute(session, {"edits": [fill("1"), fill("2")]})
    assert "not run (proof complete)" in reply
    session.interrupt.assert_awaited_once()
    session.root.fill.assert_awaited_once()


@pytest.mark.asyncio
@pytest.mark.parametrize("error", [model.InternalError("broken"), model.LMUnreachable("offline")])
async def test_internal_error_stops_writes(session, error):
    session.root.fill.side_effect = error
    _, failed = await execute(session, {"edits": [fill("1"), fill("2")]})
    assert failed and session.quit_info is not None
    session.root.fill.assert_awaited_once()


@pytest.mark.asyncio
async def test_singleton_list_respects_same_cooldown_exemption(session, monkeypatch):
    monkeypatch.setattr(mcp.config, "ENABLE_MUTATE_COOLDOWN", True)
    executor = mcp.ToolExecutor(session, count_on_dispatch=True)
    executor._last_mutate_fail_time = mcp.time()
    await executor.execute("edit", {"edits": [fill("1", {"operation": "Intro"}, obvious())]})
    session.root.fill.assert_awaited_once()


@pytest.mark.asyncio
@pytest.mark.parametrize("reason", ["finish", "timeout"])
async def test_stop_early(session, reason):
    if reason == "finish":
        session.proof_scope_unfinished_nodes.return_value = set()
    else:
        session.elapsed_working_time = Mock(side_effect=[0, 10000])
    reply, failed = await execute(session, {"edits": [fill("1"), fill("2")]})
    assert not failed and "[2] fill 2 — not run" in reply
    assert session.interrupt.await_count == (reason == "finish")
    session.root.fill.assert_awaited_once()


@pytest.mark.asyncio
@pytest.mark.parametrize("args", [
    None, [fill("1")],
    {"edits": []}, {"edits": [None, {}, fill("1", {})]},
    {"edits": [fill("2")], **fill("1")}, {"edits": [{"edits": [fill("2")]}]},
    {"edits": [fill("1"), fill("2", obvious("\ud800"))]},
])
async def test_no_mutation(session, args):
    _, failed = await execute(session, args)
    assert failed and session.quit_info is None
    session.root.fill.assert_not_awaited()


@pytest.mark.parametrize("era", ERAS)
@pytest.mark.parametrize("flat", [False, True])
def test_mcp_batch_executes_valid_items_and_reports_rejected_ones(session, era, flat):
    from IsaMini.AoA.driver_codex import Codex_Driver
    if flat:
        session.transform_tool_schema = Codex_Driver.transform_tool_schema.__get__(session)
    branch = split()
    branch["proofs"][1]["body"] = [{}]
    args = {"edits": [fill("1"), fill("2", {}), fill("3", branch)]}
    async def calls(client):
        return wire(await client.call_tool("edit", args))
    reply = asyncio.run(served(session, era, calls))
    assert not reply.get("isError", False), reply
    result = reply["content"][0]["text"]
    assert "[2] fill 2 — failed" in result and "edits[2].proof_operations" in result
    assert [a.args[0] for a in session.root.fill.await_args_list] == ["1", "3"]
    mcp.P._write_quickview.assert_awaited_once()


@pytest.mark.parametrize("flat", [False, True])
def test_mcp_legacy_statements_before_sdk_validation(session, flat):
    from IsaMini.AoA.driver_codex import Codex_Driver
    if flat:
        session.transform_tool_schema = Codex_Driver.transform_tool_schema.__get__(session)
    obtain = dict(operation="Obtain", thought="Choose x.", variables=[dict(name="x", type="nat")],
                  constraints=[dict(name="eq", statement=dict(english="zero", isabelle="x = 0"))])
    branch = dict(operation="Branch", thought="Compare x with zero.", cases=[
        dict(name="pos", statement=dict(english="positive", isabelle="x > 0", conclusion="x > 0")),
        dict(name="zero", statement=dict(english="zero", isabelle="x = 0"))])
    bad = copy.deepcopy(branch)
    bad["cases"][0]["statement"]["conclusion"] = "False"
    args = dict(edits=[fill("1", obtain), fill("2", branch), fill("3", bad)])

    async def calls(client):
        return wire(await client.call_tool("edit", args))

    reply = asyncio.run(served(session, "handshake", calls))
    assert "conflicting conclusion and isabelle" in reply["content"][0]["text"]
    assert [call.args[0] for call in session.root.fill.await_args_list] == ["1", "2"]
    for call, key in zip(session.root.fill.await_args_list, ("constraints", "cases")):
        op, = call.args[1]
        assert all(set(x["statement"]) == {"english", "conclusion"} for x in op.raw[key])


def test_batch_driver_schemas(session):
    from IsaMini.AoA.driver_openai_api import DeepSeekProvider, OpenAIBase
    schema = mcp._edit_schema_for(session.runtime)
    flat = mcp._flatten_edit_schema(schema)
    for form in [schema, flat, mcp._merge_edit_operations_schema(flat)]:
        check = Draft202012Validator(form)
        assert check.is_valid(fill("1"))
        assert check.is_valid({"edits": [fill("1"), fill("2")]})
        assert not check.is_valid({"edits": []})
    strict = OpenAIBase._strict_schema(None, "edit", schema)
    assert "edits" in strict["required"]
    Draft202012Validator(strict).validate(dict(
        action=None, target_step=None, proof_operations=None, edits=[fill("1")]))
    deep = DeepSeekProvider._strict_schema(None, "edit", schema)
    assert deep["required"] == ["edits"]
    assert "edits" not in deep["properties"]["edits"]["items"]["properties"]
