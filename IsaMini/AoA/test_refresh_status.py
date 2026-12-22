"""Offline checks of refresh snapshots at the three driver boundaries."""
import asyncio
from unittest.mock import Mock, patch

import pytest

from IsaMini.AoA import driver_claude_code as cc, mcp_http_server as mcp, model
from IsaMini.AoA.driver_api import (
    AssistantMsg, COMPACTION_PROMPT, SystemMsg, ToolCall, ToolResultMsg, UserMsg)
from IsaMini.AoA.test_api_tool_budget import driver, EDIT
from IsaMini.AoA.test_corrupted_sample import (
    CORRUPTED, DONE, FakeProvider, fast_sleep, make_compaction_driver, resp)
from IsaMini.AoA.test_deep_restart import make_fork, make_loop_driver


@pytest.mark.parametrize("response_id", [None, "stored"])
def test_api_batch_and_retry(response_id):
    async def run():
        batch = resp(tool_calls=[ToolCall(i, "query", "{}") for i in ("a", "b")] + [EDIT])
        batch.response_id = response_id
        d, p = make_compaction_driver([batch, CORRUPTED, resp(), DONE], automatic=False)
        with fast_sleep():
            await d._api_loop()
        first, second, resend, retry = p.requests
        assert first == [SystemMsg("SYS"), UserMsg('INITIAL PROMPT\n{"refresh_calls_remaining": 50}')]
        prefix = [] if response_id else first + [AssistantMsg(batch)]
        assert second == resend == prefix + [
            ToolResultMsg("a", "query", "ok"), ToolResultMsg("b", "query", "ok"),
            ToolResultMsg("e", "edit", 'ok\n{"refresh_calls_remaining": 47}')]
        assert retry[-1] == UserMsg('RETRY\n{"refresh_calls_remaining": 47}')
        assert p.previous_ids == [None, response_id, response_id, response_id]
        assert p.tools == [["edit", "query", "subagent"]] * 4
        assert await d.initial_prompt() == "INITIAL PROMPT"

    asyncio.run(run())


def test_shared_counter_local_baselines():
    async def run():
        refresh = ToolCall("r", "refresh", '{"briefing":"b"}')
        parent = await driver(100)
        child = await driver(100, [resp(tool_calls=[refresh]), resp(content="summary"), DONE])
        child.parent, child.runtime = parent, parent.runtime
        child.role = model.Role_Worker(target=Mock(id="1"))
        parent.total_tool_calls = 59
        parent._total_calls_at_last_refresh = 10
        assert mcp._refresh_status(parent) == '{"refresh_calls_remaining": 1}'
        assert mcp._refresh_status(child) == '{"refresh_calls_remaining": 0}'
        with patch.object(child._executor, "tool_schemas", return_value={}):
            await child._api_loop()
        assert isinstance(child._provider, FakeProvider)
        _, summary, next_turn = child._provider.requests
        assert summary[-1] == UserMsg(COMPACTION_PROMPT)
        assert next_turn[-1].content.endswith('b\n{"refresh_calls_remaining": 50}')
        assert parent.total_tool_calls == child._total_calls_at_last_refresh == 60
        assert parent._total_calls_at_last_refresh == 10
        assert mcp._refresh_status(parent) == '{"refresh_calls_remaining": 0}'

    asyncio.run(run())


def test_refresh_rejection_uses_zero_snapshot():
    async def run():
        d = await driver(100)
        assert d._executor is not None
        text, error = await d._executor.execute("refresh", {"briefing": "b"})
        assert error and "50 more" in text and d.total_tool_calls == 1
        assert mcp._refresh_status(d) == '{"refresh_calls_remaining": 49}'

    asyncio.run(run())


def test_mcp_error_and_suppression():
    async def run():
        d = await driver(100)
        fork, _ = make_fork(d)
        assert mcp.with_refresh_status(fork, "question") == "question"
        schema = dict(description="", schema={}, annotations=None)
        with patch.object(mcp, "_tool_schemas_for", return_value={"edit": schema}), \
                patch.object(mcp, "create_sdk_mcp_server") as create:
            mcp._create_mcp_server(d)
            call = create.call_args.kwargs["tools"][0].handler
        block = {"type": "text", "text": "denied"}
        with patch.object(mcp, "_check_tool_permission", return_value="denied"):
            d.total_tool_calls = 48
            assert await call({}) == {"is_error": True, "content": [
                block, {"type": "text", "text": '{"refresh_calls_remaining": 2}'}]}
            d._nf_pending_interaction = Mock()
            assert await call({}) == {"is_error": True, "content": [block]}
            d._nf_pending_interaction = None
            d.quit_info = model.Restart()
            assert await call({}) == {"is_error": True, "content": [block]}

    asyncio.run(run())


def test_sdk_retry_restart_refresh():
    async def run():
        d = make_loop_driver(max_retries=4)
        assert isinstance(d, cc.ClaudeCode)
        d.retry_prompt = Mock(return_value="retry")
        d.log_retry = Mock()
        prompts = []
        verdicts = iter([None, model.Restart(), model.Refresh(briefing="b"), model.Surrender("done")])

        async def query(prompt):
            prompts.append(prompt)
            d.total_tool_calls += 1
            d.quit_info = next(verdicts)

        with patch.object(cc, "ClaudeSDKClient") as sdk, patch.object(d, "_pump_response"):
            sdk.return_value.__aenter__.return_value.query = query
            await d._sdk_loop()
        assert prompts == ['prove it\n{"refresh_calls_remaining": 50}',
                           'retry\n{"refresh_calls_remaining": 49}',
                           'prove it\n{"refresh_calls_remaining": 48}',
                           'prove it\n\nAgent\'s briefing:\nb\n{"refresh_calls_remaining": 50}']

    asyncio.run(run())
