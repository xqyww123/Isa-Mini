"""AoA's MCP server over HTTP (`ProofMCPHTTPServer`, `_create_mcp_server`),
driven by the `mcp` client in both MCP eras: the handshake (`initialize`)
and 2026-07-28 (`server/discover`).  Results are read in the wire form.
No Isabelle, no REPL, no model: the tools' work is a stand-in.
Run: python -m pytest IsaMini/AoA/test_mcp_transport.py
"""

import asyncio
from types import SimpleNamespace

import jsonschema
import pytest
from mcp import ClientSession
from mcp.client.streamable_http import streamable_http_client
from sse_starlette.sse import AppStatus

from IsaMini.AoA.mcp_http_server import ProofMCPHTTPServer, ToolExecutor, _tool_schemas_for
from IsaMini.AoA.model import Role_Major, Runtime, Session

ERAS = ["handshake", "2026-07-28"]


@pytest.fixture(autouse=True)
def fresh_sse_server(monkeypatch):
    # Each test starts its own Uvicorn server. The SSE shutdown watcher
    # otherwise carries the previous server's exit flag into the next test.
    monkeypatch.setattr(AppStatus, "should_exit", False)


def main_session() -> Session:
    """A main agent's session with only what the server reads of it."""
    session = Session.__new__(Session)
    session.runtime = Runtime()
    session.role = Role_Major()
    session.parent = None
    session._quit_info = None
    session._total_calls_at_last_refresh = 0
    session._nf_pending_interaction = None
    return session


def wire(model) -> dict:
    return model.model_dump(by_alias=True, mode="json", exclude_none=True)


async def served(session: Session, era: str, calls):
    """`session` registered on a server of its own, a client opened on its
    endpoint in `era`; `calls(client)`'s value, the session unregistered
    and the server shut down after."""
    server = ProofMCPHTTPServer()
    await server._ensure_serving()
    try:
        url = await server.register_session("1", session)
        assert url == f"http://127.0.0.1:{server.port}/mcp/1"
        try:
            async with streamable_http_client(url) as (read, write, *_), \
                    ClientSession(read, write) as client:
                await (client.initialize() if era == "handshake" else client.discover())
                return await calls(client)
        finally:
            await server.unregister_session("1")
    finally:
        await server.shutdown()


@pytest.fixture
def executed(monkeypatch):
    """The executor's work stood in for: `recall_removed` raises, every
    other tool answers two lines; every call is recorded."""
    seen = []

    async def execute(self, name, arguments):
        seen.append((name, arguments))
        if name == "recall_removed":
            raise RuntimeError("the tool broke")
        return f"done {name}\nsecond line", False
    monkeypatch.setattr(ToolExecutor, "execute", execute)
    return seen


@pytest.mark.parametrize("era", ERAS)
def test_tools_list_is_what_the_session_is_advertised(era):
    """Each tool `_tool_schemas_for` advertises, with its description,
    schema and annotations as they are — none rewritten on the way."""
    session = main_session()

    async def listed(client):
        return [wire(tool) for tool in (await client.list_tools()).tools]
    tools = asyncio.run(served(session, era, listed))
    advertised = _tool_schemas_for(session)
    assert [t["name"] for t in tools] == list(advertised)
    for t in tools:
        a = advertised[t["name"]]
        assert (t["description"], t["inputSchema"], t["annotations"]) == (
            a["description"], a["schema"], wire(a["annotations"]))


@pytest.mark.parametrize("era", ERAS)
def test_a_call_is_answered_its_tools_text_or_its_error(era, executed):
    """A valid call is answered the tool's text, `isError` false; invalid
    arguments the SDK's `Input validation error: …`, the executor not
    reached; a tool that raises its exception's text, `isError` true."""
    session = main_session()
    schema = _tool_schemas_for(session)["recall"]["schema"]
    invalid = {"no such argument": 1}
    with pytest.raises(jsonschema.ValidationError) as caught:
        jsonschema.validate(invalid, schema)

    async def calls(client):
        return [wire(await client.call_tool("recall", {})),
                wire(await client.call_tool("recall", invalid)),
                wire(await client.call_tool("recall_removed", {}))]
    valid, refused, broken = asyncio.run(served(session, era, calls))
    assert (valid["content"], valid.get("isError", False)) == (
        [{"type": "text", "text": "done recall\nsecond line"},
         {"type": "text", "text": '{"refresh_calls_remaining": 50}'}], False)
    assert (refused["content"], refused["isError"]) == (
        [{"type": "text", "text": f"Input validation error: {caught.value.message}"}], True)
    assert (broken["content"], broken["isError"]) == ([{"type": "text", "text": "the tool broke"}], True)
    assert executed == [("recall", {}), ("recall_removed", {})]


@pytest.mark.parametrize("era", ERAS)
def test_a_listed_tool_the_session_may_not_call_is_refused(era, executed):
    """A call `_check_tool_permission` refuses — here another answer tool
    than the pending question's — is answered its refusal, `isError` true,
    and never reaches the executor."""
    session = main_session()
    session._nf_pending_interaction = SimpleNamespace(  # type: ignore[assignment]
        answer_tool_name="answer_index", fork_allowed_tools=())

    async def calls(client):
        return wire(await client.call_tool("answer_refutation", {"accept": True, "reason": "a stand-in"}))
    refused = asyncio.run(served(session, era, calls))
    assert (refused["content"], refused["isError"]) == (
        [{"type": "text", "text": "Wrong answer tool. Use `answer_index` to answer the current question."}], True)
    assert executed == []


@pytest.mark.parametrize("era", ERAS)
@pytest.mark.parametrize("flat", [False, True])
def test_normalize_before_sdk_validation(era, executed, flat):
    from unittest.mock import Mock
    from IsaMini.AoA.driver_codex import Codex_Driver
    from IsaMini.AoA.test_edit_input import edit, obvious, split
    session = main_session()
    session._log_meta = Mock()
    if flat:
        session.transform_tool_schema = Codex_Driver.transform_tool_schema.__get__(session)
    case = split()
    if flat:
        # The merged schema uses the first 'proofs' field, CaseSplit's.
        case["proofs"][0]["body"] = obvious("fact2")

    async def calls(client):
        return [wire(await client.call_tool("edit", edit({"steps": [case]}))),
                wire(await client.call_tool("edit", edit({"steps": [case], "extra": 1})))]
    good, bad = asyncio.run(served(session, era, calls))
    assert not good.get("isError", False), good
    assert bad["isError"]
    (name, args), = executed
    assert name == "edit"
    cases = args["proof_operations"][0]["proofs"]
    for branch, op in zip(cases, [obvious("fact2"), obvious("fact0", "fact1")], strict=True):
        assert branch["body"] == (op if flat else [op])


@pytest.mark.parametrize("era", ERAS)
def test_codex_serialized_subproofs(era, executed):
    import json
    from IsaMini.AoA.driver_codex import Codex_Driver
    from IsaMini.AoA.test_edit_input import edit, obvious, split
    session = main_session()
    session.transform_tool_schema = Codex_Driver.transform_tool_schema.__get__(session)
    cases = split()
    cases["proofs"][0]["body"] = [{"operation": "Intro"}, obvious()]
    cases["proofs"][1]["body"] = [obvious()]
    args = edit(json.dumps([cases]))

    async def calls(client):
        return wire(await client.call_tool("edit", args))

    response = asyncio.run(served(session, era, calls))
    assert not response.get("isError", False), response
    assert executed == [("edit", args)]


@pytest.mark.parametrize("era", ERAS)
@pytest.mark.parametrize("english", [False, True])
def test_missing_have_name_repaired_before_mcp_validation(era, executed, english):
    from unittest.mock import Mock
    from IsaMini.AoA.test_edit_input import edit, unnamed_have
    session = main_session()
    session.root = Mock()
    session._log_meta = Mock()
    session.runtime.gen_english = english
    have = unnamed_have()
    have.pop("thought")

    async def calls(client):
        schema = next(wire(t)["inputSchema"] for t in (await client.list_tools()).tools if t.name == "edit")
        assert "name" in schema["$defs"]["Have"]["required"]
        assert "thought" not in schema["$defs"]["Have"]["required"]
        return wire(await client.call_tool("edit", edit([have])))

    result = asyncio.run(served(session, era, calls))
    assert not result.get("isError", False), result
    expected = dict(have, name="aoa_have_1")
    if not english:
        expected["statement"] = {"conclusion": "True"}
    assert executed == [("edit", edit([expected]))]


@pytest.mark.parametrize("era", ERAS)
def test_mcp_generated_names_do_not_mask_repeated_edits(era, monkeypatch):
    from unittest.mock import Mock
    from IsaMini.AoA import model
    from IsaMini.AoA.test_edit_input import edit, unnamed_have
    session = main_session()
    session._repeat_sig = None
    session._repeat_count = 0
    session.root = Mock()
    session._log_meta = Mock()
    inserted = {}
    session.root._fixed_facts_at_me.side_effect = lambda facts: facts.update(inserted)
    repeats = []

    async def execute(self, name, arguments):
        repeats.append(self._should_loop_restart(session, name, arguments))
        fact = arguments["proof_operations"][0]["name"]
        inserted[model.IsaTerm.from_agent(fact)] = model.IsaTerm.from_agent("True")
        return "ok", False

    monkeypatch.setattr(ToolExecutor, "execute", execute)

    async def calls(client):
        args = dict(edit([unnamed_have()]), action="insert_before")
        for _ in range(model.LOOP_REPEAT_THRESHOLD):
            result = wire(await client.call_tool("edit", args))
            assert not result.get("isError", False), result

    asyncio.run(served(session, era, calls))
    assert len(inserted) == model.LOOP_REPEAT_THRESHOLD
    assert repeats == [False] * (model.LOOP_REPEAT_THRESHOLD - 1) + [True]


@pytest.mark.parametrize("era", ERAS)
@pytest.mark.parametrize("flat", [False, True])
def test_mcp_prunes_only_invalid_child_before_sdk_validation(era, monkeypatch, flat):
    from unittest.mock import Mock
    from IsaMini.AoA import mcp_http_server as mcp
    from IsaMini.AoA.driver_codex import Codex_Driver
    from IsaMini.AoA.test_edit_input import edit, obvious, split
    session = main_session()
    session._log_meta = Mock()
    if flat:
        session.transform_tool_schema = Codex_Driver.transform_tool_schema.__get__(session)
    seen = []

    async def execute(self, name, arguments):
        _, original, skipped = mcp._mcp_edit_input.get()
        seen.append((original, arguments, skipped))
        return "ok", False

    monkeypatch.setattr(ToolExecutor, "execute", execute)
    case = split()
    case["proofs"][1]["body"] = [{}]

    async def calls(client):
        return wire(await client.call_tool("edit", edit([case])))

    response = asyncio.run(served(session, era, calls))
    assert not response.get("isError", False), response
    (original, args, skipped), = seen
    assert original == edit([case])
    nil, cons = args["proof_operations"][0]["proofs"]
    assert nil["body"] == (obvious("fact2") if flat else [obvious("fact2")])
    assert cons["body"] == ("GivenLater" if flat else [])
    assert len(skipped) == 1 and skipped[0].case == "Cons"
    # The SDK's representation also has to survive the shared edit path.
    from IsaMini.AoA import model
    model.bind_session_context(session)
    parsed, = model.Parse_Op_List(mcp.normalize_edit(session, args)["proof_operations"],
                                  "proof_operations")
    assert parsed.raw["proofs"][1]["body"] == []
