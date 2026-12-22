"""Offline retry tests for the Responses streaming loop."""
import re
import unittest
from contextlib import asynccontextmanager
from types import SimpleNamespace as NS
from unittest.mock import AsyncMock, MagicMock, patch

import httpx
import openai

from IsaMini.AoA.driver_openai_api import OpenAIResponsesProvider
from IsaMini.AoA.language_model_driver import _QuotaError


class Stream:
    def __init__(self, *events):
        self.events = events
        self.close = AsyncMock()

    async def __aiter__(self):
        for event in self.events:
            if isinstance(event, Exception):
                raise event
            yield event


def item(text):
    return NS(type="response.output_item.done",
              item=NS(type="message", content=[NS(text=text)]))


def rate_limit(reason):
    return openai.RateLimitError(reason, response=MagicMock(status_code=429), body=None)


class ResponsesBackoff(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        with patch("openai.AsyncOpenAI"):
            self.provider = OpenAIResponsesProvider("gpt-5.5")
        self.create = AsyncMock()
        self.provider._client.responses.create = self.create
        self.logs: list[str] = []
        self.provider._log = self.logs.append

    async def test_stream_failures_share_backoff_until_next_chat(self):
        whitespace = NS(type="response.output_text.delta", delta=" " * 4200)
        completed = NS(type="response.completed", response=NS(id="1", output=[], usage=None))
        streams = [Stream(whitespace) for _ in range(3)] + [
            Stream(), Stream(), Stream(item("discard"), httpx.ReadError("lost")),
            Stream(item("keep"), completed)]
        second = [Stream(), Stream(item("next"), completed)]
        self.create.side_effect = [*streams, rate_limit("busy"), *second]
        delays = []
        in_timeout = False

        @asynccontextmanager
        async def timeout(seconds):
            nonlocal in_timeout
            in_timeout = True
            try:
                yield
            finally:
                in_timeout = False

        async def sleep(delay):
            self.assertFalse(in_timeout)
            delays.append(delay)

        with patch("asyncio.timeout", timeout), patch("asyncio.sleep", sleep):
            self.assertEqual((await self.provider.chat([], [])).content, "keep")
            self.assertEqual(delays, [2, 4, 8, 16, 30, 30])
            self.assertEqual(re.findall(r"attempt (\d+)", "\n".join(self.logs)),
                             ["1", "2", "3", "4", "5", "6"])
            delays.clear()
            self.assertEqual((await self.provider.chat([], [])).content, "next")
            self.assertEqual(delays, [2, 4])
        for stream in streams + second:
            stream.close.assert_awaited_once_with()

    async def test_quota_exhaustion_propagates_immediately(self):
        self.create.side_effect = [rate_limit("insufficient_quota")]
        with patch("asyncio.sleep") as sleep, self.assertRaises(_QuotaError):
            await self.provider.chat([], [])
        sleep.assert_not_awaited()
        self.create.assert_awaited_once()


if __name__ == "__main__":
    unittest.main()
