"""Offline per-dispatch budget tests with the API driver and real ToolExecutor."""
import asyncio
from unittest.mock import patch

import pytest

from IsaMini.AoA import mcp_http_server as mcp, model
from IsaMini.AoA.driver_api import ToolCall
from IsaMini.AoA.test_corrupted_sample import FakeProvider, make_driver, resp, _drive_forks, results_of


def prepare(d):
    d._nf_pending_interaction = None
    d._repeat_sig = None
    d._repeat_count = 0
    d._missing_lemma_survey_interval = 0
    d._owned_tasks = set()
    d.last_proof_op_time = mcp.time()
    d.log_tool_call = d.log_tool_response = lambda *a: None


async def driver(limit, script=()):
    d = make_driver(FakeProvider(script))
    prepare(d)
    d.max_tool_calls = limit
    with patch.object(model.Session, "initialize"):
        await d.initialize(None)
    return d


EDIT = ToolCall("e", "edit", "{}")
DELETE = ToolCall("d", "delete", "{}")
OK = ("ok", False)


def test_last_slot_serial():
    async def run():
        d = await driver(1)
        seen = []

        async def edit(session, args):
            seen.append(session.total_tool_calls)
            return OK

        with patch.object(mcp, "_edit_tool_logic", edit), patch.object(mcp, "_delete_tool_logic") as delete:
            results = await d._execute_tool_calls([EDIT, DELETE, EDIT])
        assert seen == [1]
        delete.assert_not_awaited()
        assert [tc.id for tc, _ in results] == ["e", "d"]
        assert results[0][1] == OK and results[1][1][1]
        assert isinstance(d.quit_info, model.ResourceExhausted)
        assert d._interrupted and d.total_tool_calls == 1

    asyncio.run(run())


def test_query_order_and_interrupted_serial_tail():
    async def run():
        d = await driver(2)
        done = asyncio.Event()
        order = []

        async def query(session, args):
            i = args["i"]
            if i == 1:
                await asyncio.wait_for(done.wait(), 2)
            order.append(i)
            done.set()
            return str(i), False

        calls = [EDIT] + [ToolCall(str(i), "query", f'{{"i":{i}}}') for i in (1, 2, 3)]
        with patch.object(mcp, "_query_tool_logic", query), patch.object(mcp, "_edit_tool_logic") as edit:
            results = await d._execute_tool_calls(calls)
        assert order == [2, 1]
        edit.assert_not_awaited()
        assert [tc.id for tc, _ in results] == ["1", "2", "3"]
        assert [r for _, r in results[:2]] == [("1", False), ("2", False)]
        assert results[2][1][1] and isinstance(d.quit_info, model.ResourceExhausted)
        assert d._interrupted and d.total_tool_calls == 2

    asyncio.run(run())


@pytest.mark.parametrize("quit_info", [None, model.Restart(), model.TechnicalFailure("prior")])
def test_rejected_before_validation(quit_info):
    async def run():
        d = await driver(0 if quit_info is None else 1)
        d.quit_info = quit_info
        with patch.object(mcp, "_find_lone_surrogate") as validate:
            _, error = await d._executor.execute("edit", {})
        validate.assert_not_called()
        assert error and d._interrupted and d.total_tool_calls == 0
        if quit_info is None:
            assert isinstance(d.quit_info, model.ResourceExhausted)
        else:
            assert d.quit_info is quit_info

    asyncio.run(run())


def test_counted_rejections_and_failures():
    async def run():
        d = await driver(4)
        assert (await d._executor.execute(model.TOOL_ANSWER_INDEX, {}))[1]
        assert d.total_tool_calls == 1
        assert (await d._executor.execute("edit", {"x": "\ud800"}))[1]
        assert d.total_tool_calls == 2
        with patch.object(mcp, "_query_tool_logic", side_effect=asyncio.CancelledError):
            with pytest.raises(asyncio.CancelledError):
                await d._execute_tool_calls([ToolCall("q", "query", "{}")])
        assert d.total_tool_calls == 3 and d.quit_info is None
        with patch.object(mcp, "_query_tool_logic", side_effect=ValueError("probe")):
            msg, error = await d._executor.execute("query", {})
        assert error and "probe" in msg and isinstance(d.quit_info, model.TechnicalFailure)
        assert d.total_tool_calls == 4

    asyncio.run(run())


@pytest.mark.parametrize("api", [True, False])
def test_refresh_snapshot(api):
    async def run():
        d = await driver(51)
        executor = d._executor if api else mcp.ToolExecutor(d)
        d.total_tool_calls = 49
        args = {"briefing": "summary"}
        assert (await executor.execute("refresh", args))[1]
        assert d.quit_info is None and d.total_tool_calls == 49 + int(api)
        d.total_tool_calls = 50
        assert not (await executor.execute("refresh", args))[1]
        assert isinstance(d.quit_info, model.Refresh) and d.total_tool_calls == 50 + int(api)

    asyncio.run(run())


def test_last_slot_proof_finishes():
    async def run():
        d = await driver(1, [resp(tool_calls=[EDIT])])
        with patch.object(d._executor, "tool_schemas", return_value={}), \
                patch.object(mcp, "_edit_tool_logic", return_value=OK) as edit:
            await d._api_loop()
        edit.assert_awaited_once()
        assert d.quit_info is None and d.total_tool_calls == 1

    asyncio.run(run())


@pytest.mark.parametrize("answered", [True, False])
def test_nested_fork_last_slot(answered):
    async def run():
        answer = ToolCall("a", model.TOOL_ANSWER_INDEX, "{}")
        # In the second case a disallowed edit takes the last slot before the answer.
        calls = [answer, DELETE] if answered else [EDIT, answer, DELETE]
        d = await driver(2, [resp(tool_calls=calls)])
        forks = []

        def executor(fork):
            forks.append(fork)
            prepare(fork)
            fork.max_tool_calls = d.max_tool_calls
            return mcp.ToolExecutor(fork, count_on_dispatch=True)

        async def submit(fork, name, args):
            # Deliberately settle without interrupting. The tail must still stop.
            fork.fork_pending.answer.set_result("answered")
            return OK

        async def query(session, args):
            result, _ = await _drive_forks(session, executor)
            return result, False

        with patch.object(mcp, "_query_tool_logic", query), patch.object(mcp, "_answer_tool_dispatch", submit):
            [(_, (text, error))] = await d._execute_tool_calls([ToolCall("q", "query", "{}")])
        assert d.total_tool_calls == 2
        [fork] = forks
        assert [i for i, _ in results_of(fork._messages)] == (["a"] if answered else ["e", "a"])
        if answered:
            assert (text, error) == ("answered", False) and d.quit_info is fork.quit_info is None
        else:
            assert error and isinstance(d.quit_info, model.ResourceExhausted)
            exc = fork.fork_pending.answer.exception()
            assert isinstance(exc, model.SessionQuit) and exc.quit_info is d.quit_info

    asyncio.run(run())
