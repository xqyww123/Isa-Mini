"""Offline tests through the API loop, with a scripted generation SDK."""
import asyncio
import unittest
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
from unittest.mock import AsyncMock, MagicMock, patch

import httpx
from Isabelle_RPC_Host import IsabelleError, IsabelleInterrupt
from IsaMini.AoA.driver_claude_code import ClaudeCode
from IsaMini.AoA.driver_openai_api import CodexResponsesProvider, OpenAIResponsesProvider
from IsaMini.AoA.mcp_http_server import _edit_schema_for
from IsaMini.AoA.model import Role_Worker, Runtime, TOOL_ANSWER_INDEX
from IsaMini.AoA.test_corrupted_sample import (
    ANSWER_CALL, FakeProvider, LONE, _drive_forks, fast_sleep, make_driver)
from IsaMini.AoA.toplevel import _report_request_counts


def completed(text="ok", *, answer=False):
    item = (NS(type="function_call", call_id="1", name=TOOL_ANSWER_INDEX, arguments="{}")
            if answer else NS(type="message", content=[NS(text=text)]))
    return NS(id="1", status="completed", output=[item], usage=None)


def stream(response):
    events = MagicMock(close=AsyncMock())
    if isinstance(response, Exception):
        events.__aiter__.side_effect = response
    else:
        events.__aiter__.return_value = [NS(type="response.completed", response=response)]
    return events


def driver(*script):
    with patch("openai.AsyncOpenAI"):
        provider = OpenAIResponsesProvider("gpt-5.5")
    provider.format_tools = lambda tool_info: []
    provider._client.responses.create = AsyncMock(side_effect=script)
    return make_driver(provider)


class RequestCounts(unittest.IsolatedAsyncioTestCase):
    def test_general_responses_respects_explicit_strict_opt_in(self):
        schema = {"type": "object", "properties": {"x": {"type": "string"}}}
        for strict in (False, True):
            with self.subTest(strict_tools=strict), patch("openai.AsyncOpenAI"):
                provider = OpenAIResponsesProvider("gpt-5.5", strict_tools=strict)
                tool, = provider.format_tools({"sample": {"description": "Sample", "schema": schema}})
                self.assertIs(tool["strict"], strict)
                self.assertEqual("x" in tool["parameters"].get("required", []), strict)

    async def test_codex_sends_non_strict_recursive_tools(self):
        schema = _edit_schema_for(Runtime())
        info = {"edit": {"description": "Edit", "schema": schema},
                "recall": {"description": "Recall", "schema": {"type": "object"}}}
        for strict in (False, True):
            with self.subTest(strict_tools=strict), patch("openai.AsyncOpenAI"):
                provider = CodexResponsesProvider("gpt-6-sol", strict_tools=strict)
                create = AsyncMock(return_value=stream(completed()))
                provider._client.responses.create = create
                await provider.chat([], provider.format_tools(info))
                tools = create.await_args.kwargs["tools"]
                self.assertEqual([t["name"] for t in tools], list(info))
                for tool in tools:
                    self.assertIs(tool["strict"], False)
                edit = tools[0]["parameters"]
                self.assertEqual(edit, schema)
                self.assertNotIn("required", edit)
                self.assertEqual(edit["$defs"]["Proof"]["items"], {"$ref": "#/$defs/Operation"})

    async def test_background_and_poll(self):
        d = driver(stream(httpx.ReadTimeout("")), NS(id="1", status="queued"))
        assert isinstance(d._provider, OpenAIResponsesProvider)
        sdk = d._provider._client.responses
        sdk.retrieve = AsyncMock(side_effect=[NS(status="in_progress"), completed()])
        with fast_sleep():
            await d._api_loop()
        self.assertEqual(sdk.retrieve.await_count, 2)
        self.assertEqual(d.runtime.request_counts(), (2, 1, 1, 1))

    async def test_sdk_resend(self):
        d = driver()
        send = AsyncMock(side_effect=[httpx.ReadTimeout(""), stream(completed())])

        async def create(**kwargs):
            try:
                return await send()
            except httpx.ReadTimeout:
                return await send()

        assert isinstance(d._provider, OpenAIResponsesProvider)
        with patch.object(d._provider._client.responses, "create", create):
            await d._api_loop()
        self.assertEqual(send.await_count, 2)
        self.assertEqual(d.runtime.request_counts(), (1, 0, 1, 1))

    async def test_corrupted_sample(self):
        d = driver(stream(completed(LONE)), stream(completed()))
        with fast_sleep():
            await d._api_loop()
        self.assertEqual(d.runtime.request_counts(), (2, 1, 2, 1))

    async def test_cancel_backoff(self):
        d = driver(stream(TimeoutError()))
        with patch("asyncio.sleep", side_effect=asyncio.CancelledError), \
                self.assertRaises(asyncio.CancelledError):
            await d._api_loop()
        self.assertEqual(d.runtime.request_counts(), (1, 0, 0, 0))

    async def test_shared_and_independent_runs(self):
        parent = driver(stream(completed(answer=True)))
        worker, summary, other = [driver(stream(completed())) for _ in range(3)]
        worker.parent = parent
        worker.role = Role_Worker(MagicMock())
        worker.runtime = summary.runtime = parent.runtime
        fork, *_ = await asyncio.gather(
            _drive_forks(parent, fast=False), worker._api_loop(),
            summary._compact([], recent_rounds=0), other._api_loop())
        self.assertEqual(fork[0], "ANSWERED")
        parent._accumulate_sub_session_costs(worker)
        self.assertEqual(parent.runtime.request_counts(), (3, 0, 3, 3))
        self.assertEqual(other.runtime.request_counts(), (1, 0, 1, 1))

    async def test_partial_coverage(self):
        parent = driver(stream(completed()))
        await parent._api_loop()
        parent._fork_provider = lambda mode: FakeProvider([ANSWER_CALL])
        await _drive_forks(parent)
        self.assertEqual(parent.runtime.request_counts(), (-1, -1, -1, 2))
        with TemporaryDirectory() as path, patch("tempfile.mkdtemp", return_value=path):
            cli = ClaudeCode()
            cli._accumulate_cost(MagicMock(session_id="1", total_cost_usd=1, usage={"input_tokens": 1}))
            self.assertEqual(cli.runtime.request_counts(), (-1, -1, -1, 1))

    async def test_old_callback_only(self):
        connection = AsyncMock()
        name = "IsaMini.request_counts"
        connection.callback.side_effect = IsabelleError([f"Unknown callback: {name}"], None)
        await _report_request_counts(connection, Runtime())
        connection.callback.assert_awaited_once_with(name, (0, 0, 0, 0))
        for error in (IsabelleInterrupt, IsabelleError):
            connection.callback.side_effect = error(["Interrupt"], None)
            with self.assertRaises(error):
                await _report_request_counts(connection, Runtime())
