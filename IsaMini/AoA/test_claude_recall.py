"""Offline checks of the Claude SDK hook and the shared proof executor."""
from pathlib import Path
from mcp.types import CallToolResult
from unittest.mock import Mock, patch

import pytest

from IsaMini.AoA import driver_claude_code as cc, mcp_http_server as mcp, model
from IsaMini.AoA.test_session_quit import make_session

pytestmark = pytest.mark.asyncio


@pytest.fixture
def driver(tmp_path):
    d = cc.ClaudeCode.__new__(cc.ClaudeCode)
    vars(d).update(vars(make_session()))
    d._model_time_start = d._conversation_id = d._client = None
    d.total_model_time = 0.0
    d.log_budget_exhausted = Mock()
    d._tool_audits = model.PendingToolAudits()
    d.working_dir = str(tmp_path)
    d.YAML_path = str(tmp_path / "proof.yaml")
    Path(d.YAML_path).write_text("goal: P\nproof: empty\n")
    d.refresh_YAML = Mock()
    return d


@pytest.mark.parametrize("role", [model.Role_Major(), model.Role_Worker(target=Mock())])
async def test_claude_proof_access_only_through_mcp(driver, role, tmp_path):
    driver.role = role
    recall = "mcp__proof__recall"
    assert driver.tool_name(model.TOOL_READ) == recall
    assert recall in driver._role_allowed_tools()
    assert "Grep" not in driver._role_allowed_tools()
    plan = tmp_path / ".claude" / "plans"
    plan.mkdir(parents=True)
    (plan / "linked").symlink_to(driver.YAML_path)
    denied = [
        ("Grep", {}), ("Grep", {"path": ".claude/plans"}),
        ("Grep", {"path": driver.YAML_path}), ("Read", {}),
        ("Read", {"file_path": ".claude/plans/linked"}),
        ("Read", {"file_path": ".claude/plans/../../proof.yaml"}),
        ("Read", {"file_path": driver.YAML_path}),
        ("Write", {"file_path": driver.YAML_path}),
        ("Edit", {"file_path": "proof.yaml"}), ("Bash", {}),
    ]
    for tool, args in denied:
        message = await driver.permission_control(
            {"tool_name": tool, "tool_input": args}, "blocked", {})
        hook = message["hookSpecificOutput"]
        assert hook["permissionDecision"] == "deny"
        reason = hook["permissionDecisionReason"]
        assert "proof.yaml" not in reason and driver.working_dir not in reason
        if tool in ("Read", "Grep"):
            assert recall in reason
    assert driver.total_tool_calls == 0
    for tool in ("Read", "Write", "Edit"):
        args = {"file_path": ".claude/plans/example.md"}
        assert await driver.permission_control({"tool_name": tool, "tool_input": args}, tool, {}) == {}
    assert driver.total_tool_calls == 3


async def test_claude_recall_counts_once_and_restarts_at_shared_threshold(driver):
    ex = mcp.ToolExecutor(driver)
    args = {"line": 1, "range": 2}
    request = {"tool_name": "mcp__proof__recall", "tool_input": args}
    limit = model.LOOP_REPEAT_THRESHOLD
    with patch.object(driver, "request_restart") as restart:
        for i in range(1, limit + 1):
            assert await driver.permission_control(request, str(i), {}) == {}
            assert driver.total_tool_calls == i - 1
            text, error = await ex.execute("recall", args)
            assert driver.total_tool_calls == i
            if i < limit:
                assert not error and "goal: P" in text
                restart.assert_not_awaited()
            else:
                assert error and "Loop detected" in text
                restart.assert_awaited_once()
    assert [entry for entry in driver.logged if entry[0] == "call"] == [
        ("call", "mcp__proof__recall", args)] * (limit - 1)


async def test_claude_last_slot_is_usable_and_mcp_cannot_reuse_it(driver):
    from IsaMini.AoA.test_tool_audit import capture

    events = capture(driver)
    ex = mcp.ToolExecutor(driver)
    driver.max_tool_calls = 1
    req = {"tool_name": "mcp__proof__recall", "tool_input": {}}
    assert await driver.permission_control(req, "r", {}) == {}
    assert driver.total_tool_calls == 0
    text, failed = await ex.execute("recall", {})
    assert not failed and "goal: P" in text
    assert driver.total_tool_calls == 1
    assert driver.quit_info is None
    assert (await ex.execute("recall", {}))[1]
    assert driver.total_tool_calls == 1
    assert isinstance(driver.quit_info, model.ResourceExhausted)
    driver.refresh_YAML.assert_called_once()
    assert [e["source"] for e in events if e["phase"] == "counted"] == ["mcp"]


@pytest.mark.parametrize("native_first", [True, False])
async def test_claude_native_and_mcp_share_one_budget(driver, native_first):
    driver.max_tool_calls = 1
    ex = mcp.ToolExecutor(driver)
    req = {"tool_name": "Read", "tool_input": {"file_path": ".claude/plans/example.md"}}
    if native_first:
        assert await driver.permission_control(req, "native", {}) == {}
        assert (await ex.execute("recall", {}))[1]
        driver.refresh_YAML.assert_not_called()
    else:
        assert not (await ex.execute("recall", {}))[1]
        denied = await driver.permission_control(req, "native", {})
        assert denied["hookSpecificOutput"]["permissionDecision"] == "deny"
    assert driver.total_tool_calls == 1
    assert isinstance(driver.quit_info, model.ResourceExhausted)


async def test_claude_finished_proof_on_last_call_does_not_trigger_retry():
    from IsaMini.AoA.test_deep_restart import make_loop_driver

    d = make_loop_driver(max_retries=3)
    assert isinstance(d, cc.ClaudeCode)
    d._repeat_sig = None
    d._repeat_count = 0
    d.max_tool_calls = 1
    d.proof_scope_unfinished_nodes = lambda: set()
    ex = mcp.ToolExecutor(d)

    async def finish(client, session):
        assert not (await ex.execute("edit", {}))[1]

    with patch.object(cc, "ClaudeSDKClient"), patch.object(d, "_pump_response", finish), \
            patch.object(mcp, "_edit_tool_logic", return_value=("done", False)) as edit:
        await d._sdk_loop()
    edit.assert_awaited_once()
    assert d.total_tool_calls == 1 and d.quit_info is None and d._retry_count == 0


async def test_concurrent_claude_recalls_contend_for_the_last_slot(driver, sdk_call):
    import asyncio

    driver.max_tool_calls = 1
    started, release = asyncio.Event(), asyncio.Event()

    async def read(session, args):
        started.set()
        await asyncio.wait_for(release.wait(), 2)
        return "goal: P", False

    with patch.object(mcp, "_read_tool_logic", side_effect=read) as handler:
        first = asyncio.create_task(sdk_call("recall", {"line": 1}, "first"))
        await asyncio.wait_for(started.wait(), 2)
        assert (await sdk_call("recall", {"line": 2}, "second")).is_error
        release.set()
        result = await first
        assert not result.is_error and result.content[0].text == "goal: P"
    handler.assert_awaited_once()
    assert driver.total_tool_calls == 1


@pytest.fixture
def sdk_call(driver):
    """Go through both the Claude hook and the SDK's real argument validator."""
    entry = mcp._create_mcp_server(driver).get_request_handler("tools/call")
    assert entry is not None

    async def call(name, args, call_id):
        req = {"tool_name": driver.tool_name(name), "tool_input": args}
        assert await driver.permission_control(req, call_id, {}) == {}
        result = await entry.handler(Mock(), entry.params_type(name=name, arguments=args))
        assert isinstance(result, CallToolResult)
        event = "PostToolUseFailure" if result.is_error else "PostToolUse"
        await driver._resume_model_timer({"hook_event_name": event}, call_id, {})
        return result

    return call


@pytest.mark.parametrize("tool,args,reason", [
    ("edit", {"edits": []}, "non-empty edits array"),
    ("recall", {"line": "not an integer"}, "Input validation error"),
])
async def test_claude_sdk_rejections_use_the_last_slot(driver, sdk_call, tool, args, reason):
    from IsaMini.AoA.test_tool_audit import capture, reconcile

    events = capture(driver)
    driver.max_tool_calls = 1
    failed = await sdk_call(tool, args, "first")
    assert failed.is_error and reason in failed.content[0].text
    assert driver.total_tool_calls == 1 and driver.quit_info is None
    second = await sdk_call(tool, args, "second")
    assert second.is_error and "Budget exhausted" in second.content[0].text
    assert driver.total_tool_calls == 1 and isinstance(driver.quit_info, model.ResourceExhausted)
    driver.refresh_YAML.assert_not_called()
    mcp_events = [e for e in events if e["source"] == "mcp"]
    assert [e["reason"] for e in reconcile(driver, mcp_events, "mcp")] == ["validation", "budget"]
    assert not any(e["phase"] == "executing" for e in events)
    assert [e["source"] for e in events if e["phase"] == "counted"] == ["mcp"]


async def test_claude_sdk_recall_after_invalid_call_charged_exactly_once(driver, sdk_call):
    from IsaMini.AoA.test_tool_audit import capture, reconcile

    events = capture(driver)
    driver.max_tool_calls = 2
    assert (await sdk_call("edit", {"edits": []}, "bad")).is_error
    result = await sdk_call("recall", {}, "good")
    assert not result.is_error and "goal: P" in result.content[0].text
    assert driver.total_tool_calls == 2 and driver.quit_info is None
    driver.refresh_YAML.assert_called_once()
    ends = reconcile(driver, [e for e in events if e["source"] == "mcp"], "mcp")
    assert [e["status"] for e in ends] == ["rejected", "completed"]
    assert [e["tool"] for e in events if e["phase"] == "executing"] == ["recall"]


async def test_claude_sdk_refresh_uses_pre_call_budget(driver, sdk_call):
    driver.total_tool_calls = 49
    driver.max_tool_calls = 51
    args = {"briefing": "pending theorem"}
    result = await sdk_call("refresh", args, "early")
    assert result.is_error and "1 more" in result.content[0].text
    assert driver.total_tool_calls == 50 and driver.quit_info is None
    assert not (await sdk_call("refresh", args, "ready")).is_error
    assert driver.total_tool_calls == 51 and isinstance(driver.quit_info, model.Refresh)
