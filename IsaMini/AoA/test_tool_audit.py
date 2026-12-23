"""Offline reconciliation across API dispatch, HTTP, SDK hooks and exec events."""
import asyncio
import json
import sys
from unittest.mock import patch

import pytest

from IsaMini.AoA import driver_claude_code as cc, mcp_http_server as mcp, model
from IsaMini.AoA.driver_api import ToolCall
from IsaMini.AoA.test_api_tool_budget import driver, prepare, EDIT, DELETE, OK
from IsaMini.AoA.test_codex_fork import codex_root
from IsaMini.AoA.test_corrupted_sample import _drive_forks, resp
from IsaMini.AoA.test_session_quit import make_session


def capture(session):
    events = []
    session._log_meta = lambda event, **kw: events.append(kw) if event == "TOOL_AUDIT" else None
    return events


def reconcile(session, events, source):
    calls = {}
    totals = []
    for event in events:
        assert event["source"] == source
        calls.setdefault(event["call_id"], []).append(event)
        if event["phase"] == "counted":
            totals.append(event["total_tool_calls"])
    assert totals == list(range(1, session.total_tool_calls + 1))
    for call in calls.values():
        phases = [e["phase"] for e in call]
        assert phases == ["attempt", *(p for p in ("counted", "executing") if p in phases), "end"]
    return [call[-1] for call in calls.values()]


def test_parallel_reused_id():
    async def run():
        d = await driver(2)
        events = capture(d)
        done = asyncio.Event()

        async def query(session, args):
            if args["i"] == 1:
                await asyncio.wait_for(done.wait(), 2)
            done.set()
            return OK

        queries = [ToolCall("same", "query", json.dumps({"i": i})) for i in (1, 2, 3)]
        with patch.object(mcp, "_query_tool_logic", query):
            results = await d._execute_tool_calls(queries + [EDIT])
        assert len(results) == 3 and results[-1][1][1]
        a, b, refused = reconcile(d, events, "api")
        assert all(e["provider_id"] == "same" and e["tool"] == "query" for e in events)
        assert [e["call_id"] for e in events if e["phase"] == "executing"] == [a["call_id"], b["call_id"]]
        assert a["status"] == b["status"] == "completed" and events.index(b) < events.index(a)
        assert refused["status"] == "rejected" and refused["reason"] == "budget"
        assert [e["call_id"] for e in events if e["phase"] == "counted"] == [a["call_id"], b["call_id"]]

    asyncio.run(run())


def test_counted_gates_and_channel(monkeypatch):
    monkeypatch.setattr(mcp.config, "ENABLE_MUTATE_COOLDOWN", True)

    async def run():
        d = await driver(5)
        events = capture(d)
        ex = d._executor
        assert ex is not None
        assert (await ex.execute(model.TOOL_ANSWER_INDEX, {}))[1]
        assert (await ex.execute("edit", {"x": "\ud800"}))[1]
        assert (await ex.execute("other", {}))[1]
        with patch.object(mcp, "time", return_value=10):
            [(_, error), (_, cancelled)] = await d._execute_tool_calls([DELETE, EDIT])
        assert error[1] and cancelled == (ex._BATCH_CANCEL_MSG, True)
        ends = reconcile(d, events, "api")
        assert d.total_tool_calls == len(ends) == 5
        assert [e["status"] for e in ends] == ["rejected"] * 3 + ["error", "cancelled"]
        assert [e["reason"] for e in ends] == [
            "permission", "corrupted_input", "unknown_tool", "tool_error", "cooldown"]
        assert [e["provider_id"] for e in events if e["phase"] == "executing"] == ["d"]

    asyncio.run(run())


@pytest.mark.parametrize("exc,reason", [
    (model.SessionQuit(model.TechnicalFailure("secret")), "session_quit"),
    (model.LMUnreachable("secret"), "lm_unreachable"),
    (ValueError("secret"), "technical_failure"),
    (EOFError("secret"), "connection_lost"),
    (asyncio.CancelledError("secret"), "task_cancelled"),
])
def test_exception(exc, reason):
    async def run():
        d = await driver(1)
        assert d._executor is not None
        events = capture(d)
        cancelled = isinstance(exc, (EOFError, asyncio.CancelledError))
        with patch.object(mcp, "_query_tool_logic", side_effect=exc):
            if cancelled:
                with pytest.raises(asyncio.CancelledError) as caught:
                    await d._executor.execute("query", {})
                assert caught.value is exc or (isinstance(exc, EOFError) and str(caught.value) == "connection lost")
            else:
                text, error = await d._executor.execute("query", {})
                assert error and "secret" in text and d.quit_info is not None
        [end] = reconcile(d, events, "api")
        assert [e["phase"] for e in events] == ["attempt", "counted", "executing", "end"]
        assert end["status"] == ("cancelled" if cancelled else "error")
        assert end["reason"] == reason and "secret" not in repr(events)

    asyncio.run(run())


def test_prompt_and_answer_are_separate_dispatches():
    async def run():
        d = await driver(2)
        events = capture(d)

        async def delete(session, args):
            choice = await session._inline_interaction(model.Interaction_ConfirmLargeDelete([]), "confirm")
            return choice, False

        answer = ToolCall("a", model.TOOL_ANSWER_INDEX, '{"index": 1}')
        with patch.object(mcp, "_delete_tool_logic", delete):
            [(_, prompt), (_, result)] = await d._execute_tool_calls([DELETE, answer])
        assert not prompt[1] and result == ("proceed", False)
        a, b = reconcile(d, events, "api")
        assert a["status"] == b["status"] == "completed"
        assert [e["provider_id"] for e in events] == ["d"] * 4 + ["a"] * 4

    asyncio.run(run())


def test_fork_counts_with_parent():
    async def run():
        answer = ToolCall("a", model.TOOL_ANSWER_INDEX, "{}")
        d = await driver(2, [resp(tool_calls=[answer, DELETE])])
        events = capture(d)

        def executor(fork):
            prepare(fork)
            fork._log_meta = d._log_meta
            return mcp.ToolExecutor(fork, count_on_dispatch=True)

        async def submit(fork, name, args):
            fork.fork_pending.answer.set_result("answered")
            return OK

        async def query(session, args):
            assert (await _drive_forks(session, executor))[0] == "answered"
            return OK

        with patch.object(mcp, "_query_tool_logic", query), patch.object(mcp, "_answer_tool_dispatch", submit):
            await d._execute_tool_calls([ToolCall("q", "query", "{}")])
        ends = reconcile(d, events, "api")
        assert [e["provider_id"] for e in ends] == ["q", "a"]
        assert d.total_tool_calls == 2 and all(e["status"] == "completed" for e in ends)

    asyncio.run(run())


def test_http_permission_and_log_failure():
    async def run():
        s = make_session()
        events = capture(s)
        schema = dict(description="", schema={}, annotations=None)
        with patch.object(mcp, "_tool_schemas_for", return_value={"edit": schema}), \
                patch.object(mcp, "create_sdk_mcp_server") as create:
            mcp._create_mcp_server(s)
            call = create.call_args.kwargs["tools"][0].handler
        with patch.object(mcp, "_check_tool_permission", return_value="denied"):
            assert (await call({}))["is_error"]
        s._owned_tasks = set()
        with patch.object(mcp, "_edit_tool_logic", return_value=OK):
            assert not (await call({}))["is_error"]
            with patch.object(s, "_log_meta", side_effect=OSError):
                assert not (await call({}))["is_error"]
        assert s.total_tool_calls == 0
        assert [e["status"] for e in reconcile(s, events, "mcp")] == ["rejected", "completed"]
        assert sum(e["phase"] == "executing" for e in events) == 1

    asyncio.run(run())


def test_claude_client_hooks():
    async def run():
        d = cc.ClaudeCode.__new__(cc.ClaudeCode)
        vars(d).update(vars(make_session()))
        d._model_time_start = d._conversation_id = None
        d.working_dir, d.YAML_path = "/tmp", "/tmp/proof.yaml"
        d.total_model_time = 0
        events = capture(d)
        read = dict(tool_name="Read", tool_input={"file_path": ".claude/plans/example.md"})
        with patch.object(cc, "ClaudeSDKClient") as sdk:
            async with d._sdk_client(cc.ClaudeAgentOptions()):
                hooks = sdk.call_args.kwargs["options"].hooks
                pre = hooks["PreToolUse"][0].hooks[0]
                post = hooks["PostToolUse"][0].hooks[0]
                fail = hooks["PostToolUseFailure"][0].hooks[0]
                assert (await pre(dict(tool_name="forbidden"), "x", {}))["continue_"] is False
                assert (await pre(dict(tool_name="Grep"), "g", {}))["continue_"] is False
                assert await pre(read, "r", {}) == {}
                assert await pre(read, "i", {}) == {}
                assert await pre(read, "lost", {}) == {}
                await post(dict(hook_event_name="PostToolUse", tool_use_id="lost"), "i", {})
                await fail(dict(hook_event_name="PostToolUseFailure", is_interrupt=True), "i", {})
                await fail(dict(hook_event_name="PostToolUseFailure"), "g", {})
                await post(dict(hook_event_name="PostToolUse", tool_use_id="r"), None, {})
                await fail(dict(hook_event_name="PostToolUseFailure"), "r", {})
            async with d._sdk_client(cc.ClaudeAgentOptions()):
                hooks = sdk.call_args.kwargs["options"].hooks
                await hooks["PreToolUse"][0].hooks[0](read, "lost", {})
                await post(dict(hook_event_name="PostToolUse"), "lost", {})
                await hooks["PostToolUseFailure"][0].hooks[0](dict(hook_event_name="PostToolUseFailure"), "lost", {})
                # Only dispatch to the proof MCP server checks for repeated
                # proof calls. Native reads of the plan are independent.
                with patch.object(d, "request_restart") as restart:
                    assert await hooks["PreToolUse"][0].hooks[0](read, "loop", {}) == {}
                    await hooks["PostToolUse"][0].hooks[0](dict(hook_event_name="PostToolUse"), "loop", {})
                    restart.assert_not_awaited()
        assert [e["provider_id"] for e in events if e["phase"] == "counted"] == ["r", "i", "lost", "lost", "loop"]
        assert [e["status"] for e in reconcile(d, events, "claude")] == [
            "rejected", "rejected", "completed", "cancelled", "unknown", "error", "completed"]

    asyncio.run(run())


def test_codex_process_ids():
    async def run():
        with codex_root() as d:
            events = capture(d)

            def item(key, status=None):
                kind = "item.completed" if status else "item.started"
                return json.dumps(dict(type=kind, item=dict(type="mcp_tool_call", id=key,
                                      tool="query", server="proof", status=status)))

            async def emit(*lines):
                await d._run_codex_exec([sys.executable, "-c", "import sys; print(sys.stdin.read())"],
                                        "\n".join(lines))

            await emit(item("a"), item("b"), item("b", "failed"), item("b", "completed"))
            await emit(item("a"), item("a", "completed"), item("c"), item("c", "cancelled"),
                       item("d"), item("d"), item("d", "completed"), item(None))
            assert d.total_tool_calls == 7
            assert [e["status"] for e in reconcile(d, events, "codex")] == [
                "unknown", "error", "completed", "cancelled", "unknown", "unknown", "unknown"]

    asyncio.run(run())
