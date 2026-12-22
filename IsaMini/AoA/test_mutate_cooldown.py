"""Offline API batches through the real channel and rejection handlers."""
import asyncio
import json
from types import SimpleNamespace
from unittest.mock import patch

import pytest

from IsaMini.AoA import mcp_http_server as mcp, model
from IsaMini.AoA.driver_api import APIDriver, ToolCall
from IsaMini.AoA.test_session_quit import make_session


async def driver(worker):
    d = APIDriver.__new__(APIDriver)
    vars(d).update(vars(make_session()))
    d._owned_tasks = set()
    d._interrupted = False
    goal = SimpleNamespace(id="1", _nearest_goal_for_subagent=lambda: None)
    d.root = SimpleNamespace(locate_node_or_slot=lambda _: model.Resolved_Node(goal))
    if worker:
        d.parent = make_session(runtime=d.runtime)
        d.role = model.Role_Worker(target=goal, worker_handle=object())
    # Keep API executor setup (including budget handling), skip proof I/O.
    with patch.object(model.Session, "initialize"), patch.object(d, "refresh_YAML"):
        await d.initialize(d.root)
    return d


OP = {"operation": "Obvious", "facts": []}
FAILURES = {
    "edit": ("edit", {"proof_operations": [OP]}, "target_step"),
    "delete": ("delete", {}, "target_steps"),
    "subagent": ("subagent", {"step_id": "1"}, "whole goal"),
    "request": ("request", {}, "Provide at least one"),
    "batch": ("edit", {"proof_operations": [OP, OP]}, "target_step"),
}
NEXT = {
    "edit": {"target_step": "1", "action": "fill", "proof_operations": [OP]},
    "delete": {"target_steps": ["1"]},
}
CANCEL = (mcp.ToolExecutor._BATCH_CANCEL_MSG, True)


@pytest.mark.parametrize("first", FAILURES)
@pytest.mark.parametrize("second", NEXT)
@pytest.mark.parametrize("enabled", [False, True])
def test_same_batch(first, second, enabled, monkeypatch):
    monkeypatch.setattr(mcp.config, "ENABLE_MUTATE_COOLDOWN", enabled)

    async def run():
        d = await driver(first == "request")
        tool, args, reason = FAILURES[first]
        calls = [ToolCall("a", tool, json.dumps(args)),
                 ToolCall("b", second, json.dumps(NEXT[second]))]
        # Pass malformed calls through to the actual validator, even when
        # both calls use the same handler. Only stub the follow-up mutation.
        name = f"_{second}_tool_logic"
        original = getattr(mcp, name)
        entered = []

        async def handler(session, arguments):
            if arguments != NEXT[second]:
                return await original(session, arguments)
            entered.append(arguments)
            return ("ok", False)

        with patch.object(mcp, name, handler), patch.object(mcp, "time", return_value=10):
            results = await d._execute_tool_calls(calls)
        assert [tc.id for tc, _ in results] == ["a", "b"]
        assert d.total_tool_calls == 2
        (_, (text, error)), (_, follow_up) = results
        assert error and reason in text
        blocked = enabled and first in ("edit", "delete")
        assert follow_up == (CANCEL if blocked else ("ok", False))
        assert entered == ([] if blocked else [NEXT[second]])

    asyncio.run(run())


@pytest.mark.parametrize("middle", ["subagent", "request", "batch"])
def test_cross_batch_window(middle, monkeypatch):
    monkeypatch.setattr(mcp.config, "ENABLE_MUTATE_COOLDOWN", True)

    async def run():
        d = await driver(middle == "request")

        async def send(at, name, args):
            with patch.object(mcp, "time", return_value=at):
                call = ToolCall(str(at), name, json.dumps(args))
                [(_, result)] = await d._execute_tool_calls([call])
            return result

        assert (await send(10, "delete", {}))[1]
        tool, args, reason = FAILURES[middle]
        text, error = await send(10.5, tool, args)
        assert error and reason in text
        with patch.object(mcp, "_edit_tool_logic", return_value=("ok", False)) as edit:
            assert await send(10.699, "edit", NEXT["edit"]) == CANCEL
            edit.assert_not_awaited()
            assert await send(10.701, "edit", NEXT["edit"]) == ("ok", False)
            edit.assert_awaited_once_with(d, NEXT["edit"])

    asyncio.run(run())
