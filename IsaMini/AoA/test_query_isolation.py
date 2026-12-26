"""Offline batch query regressions, with the real formatters and candidate cache."""
import asyncio
from unittest.mock import AsyncMock, Mock

import pytest

from IsaMini.AoA import model, retrieval
from IsaMini.AoA.test_query_dedup import hit


FIRST = {"description": "first"}
BAD = {"description": "broken"}
LAST = {"description": "last"}
EXACT = {"exact_name": "exact"}
TERM = {"exact_term": "≤"}


@pytest.fixture
def session(monkeypatch):
    session = Mock(seen_entities=set(), seen_manual_note=False, search_summary_count=0,
                   interactive_retrieval=model.InteractiveRetrievalMode.NO, fork_pending=None)
    session.runtime.debug = True
    monkeypatch.setattr(retrieval, "_definition_of_name", AsyncMock(return_value=None))

    async def lookup(desc, *args, exact_name=None, **kwargs):
        name = exact_name or desc
        if name == "broken":
            raise model.IsabelleError(["XML_BODY\x05\x06"], None)
        if name == "first":
            await asyncio.sleep(0)
        return [hit(name, "result", 0.9)], [], 1

    state = session.retrieval_state.return_value
    state.semantic_knn_counted = AsyncMock(side_effect=lookup)
    state.unfold_syntax = AsyncMock(return_value=("", "raw", "normal", ""))
    token = model._session_var.set(session)
    try:
        yield session
    finally:
        model._session_var.reset(token)


def run(session, *queries):
    text, error = asyncio.run(retrieval._query_tool_logic(session, {"queries": list(queries)}))
    assert "\x05" not in text and "\x06" not in text
    return text, error


def test_yxml_batches(session):
    state = session.retrieval_state.return_value
    bad_pattern = {"description": "product", "term_patterns": ["(\x05PROD p\x05in?S. ?f p)"]}
    text, error = run(session, FIRST, LAST, bad_pattern)
    assert not error and text.startswith("- first: result\n- last: result")
    assert r"queries[2].term_patterns[0]: '\x05'" in text
    assert [c.args[0] for c in state.semantic_knn_counted.await_args_list] == ["first", "last"]
    assert session.log_retrieval.call_args.args[0] == "first; last"

    state.semantic_knn_counted.reset_mock()
    text, error = run(session, {"description": "(\x05i<n. cis)"},
                      {"description": "sum (\x05k. exp)"}, {"term_patterns": ["sum (\x05k. _) _"]})
    assert error and text.count(r"\x05") == 3
    assert all(path in text for path in ("queries[0].description", "queries[1].description",
                                         "queries[2].term_patterns[0]"))
    state.semantic_knn_counted.assert_not_awaited()


def test_yxml_before_dispatch(session):
    state = session.retrieval_state.return_value
    session.interactive_retrieval = model.InteractiveRetrievalMode.YES
    text, error = run(session, {"exact_name": "\x05"}, {"exact_term": "\x06"},
                      {"long_description": "\x06"}, {"target_type": "\x06"},
                      {"term_patterns": r'["", "\u0006"]'}, {"kinds": "\x06"})
    assert error and text.count("Warning:") == 6
    assert r"queries[4].term_patterns[1]: '\x06'" in text
    assert "queries[5].kinds[0]" in text
    state.semantic_knn_counted.assert_not_awaited()
    state.unfold_syntax.assert_not_awaited()
    session.launch_interaction.assert_not_called()
    session.log_retrieval.assert_not_called()


def test_valid_strings_and_parse_diagnostics(session):
    desc = "≤\n" + r"\x05"
    state = session.retrieval_state.return_value
    state.unfold_syntax.side_effect = model.IsabelleError(["parse\x06"], None)
    text, error = run(session, TERM, {"description": desc})
    assert not error and text.startswith(r"Error: parse\x06")
    assert state.semantic_knn_counted.await_args.args[0] == desc
    state.unfold_syntax.assert_awaited_once_with("(≤)")


def setup_path(session, mode):
    if mode == "extend":
        interaction = Mock(spec=model.Interaction_Retrieve)
        interaction.candidate_facts = AsyncMock(return_value=[hit("existing", "old", 0.9)])
        session.fork_pending = Mock(interaction=interaction)
        session.fork_pending.answer.done.return_value = False
    elif mode == "filter":
        session.interactive_retrieval = model.InteractiveRetrievalMode.YES_WITH_RECURSIVE_RETRIEVAL
        state = session.retrieval_state.return_value

        async def candidates(*args, **kwargs):
            hits, _, _ = await state.semantic_knn_counted(*args, **kwargs)
            return hits, []

        async def select(inter):
            return [f.entity for f in await inter.candidate_facts()]

        state.semantic_knn = candidates
        session.launch_interaction = AsyncMock(side_effect=select)


@pytest.mark.parametrize("mode", ["direct", "extend", "filter"])
@pytest.mark.parametrize("fields, expected", [
    ({}, ["constant", "lemma", "named theorem bundles"]),
    ({"kinds": None}, ["constant", "lemma", "named theorem bundles"]),
    ({"kinds": []}, ["constant", "lemma", "named theorem bundles"]),
    ({"kinds": ["constant"]}, ["constant"]),
    ({"kinds": ["lemma"]}, ["lemma", "named theorem bundles"]),
    ({"exact_name": "card_Un_le"}, ["constant", "lemma"]),
    ({"exact_name": "plus", "kinds": ["constant"]}, ["constant"]),
])
def test_query_kinds(session, mode, fields, expected):
    setup_path(session, mode)
    query = fields if "exact_name" in fields else {**FIRST, **fields}
    text, error = run(session, query)
    assert not error, text
    lookup = session.retrieval_state().semantic_knn_counted
    lookup.assert_awaited_once()
    assert [kind.label for kind in lookup.await_args.args[2]] == expected


def test_query_kinds_optional_in_both_schemas():
    batch = retrieval._load_schema("cc_semantic_search.jsonc")
    single = retrieval._load_schema("cc_semantic_search_single.jsonc")
    assert batch["required"] == ["queries"]
    for query in [batch["properties"]["queries"]["items"], single]:
        assert "kinds" not in query.get("required", [])
        kinds = query["properties"]["kinds"]
        assert {"constant", "lemma"} <= set(kinds["items"]["enum"])


@pytest.mark.parametrize("mode", ["direct", "extend", "filter"])
def test_middle_failure(session, mode):
    setup_path(session, mode)
    queries = [FIRST, BAD, LAST]
    if mode == "filter":
        queries.insert(0, EXACT)
    text, error = run(session, *queries)
    assert not error and text.index("first: result") < text.index("last: result")
    assert "Query: broken\n  Warning: XML_BODY\\x05\\x06" in text
    assert session.retrieval_state().semantic_knn_counted.await_count == len(queries)
    if mode == "extend":
        assert text.startswith("1. first: result\n2. last: result")
        candidates = session.fork_pending.interaction.candidate_facts.return_value
        assert [f.entity.full_name for f in candidates] == ["existing", "first", "last"]
        assert not session.seen_entities
    else:
        seen = {name.unicode for name in session.seen_entities}
        if mode == "filter":
            assert seen == {"exact", "first", "last"}
            assert "Query: first\n  - first" in text and "Query: last\n  - last" in text
            assert "Exhaustive search" not in text
        else:
            assert seen == {"first", "last"} and session.search_summary_count == 2
            assert text.count("1 new, 0 shown earlier") == 2
            assert session.log_retrieval.call_args.args[0] == "first; last"


@pytest.mark.parametrize("mode", ["direct", "extend", "filter"])
def test_all_failed(session, mode):
    setup_path(session, mode)
    text, error = run(session, BAD, BAD)
    assert error and text.count("XML_BODY") == 2 and "Exhaustive search" not in text
    assert not session.seen_entities and session.search_summary_count == 0
    if mode == "extend":
        session.fork_pending.interaction.candidate_facts.assert_not_awaited()


def test_cross_group_failures(session):
    setup_path(session, "filter")
    session.retrieval_state().unfold_syntax.side_effect = model.ArgumentError({}, "bad term")
    for good, bad in [(FIRST, {"exact_name": "broken"}), (EXACT, BAD)]:
        text, error = run(session, TERM, bad, good)
        assert not error and "bad term" in text and "XML_BODY" in text and ": result" in text
    text, error = run(session, TERM, BAD, {"exact_name": "broken"})
    assert error and text.count("XML_BODY") == 2 and "bad term" in text
    session.retrieval_state().unfold_syntax.side_effect = None
    text, error = run(session, TERM, BAD)
    assert not error and "normal ≡ raw" in text and "XML_BODY" in text


@pytest.mark.parametrize("exc", [model.IsabelleInterrupt(["Interrupt"], None),
                                 asyncio.CancelledError(), ConnectionError(), EOFError()])
@pytest.mark.parametrize("q", [FIRST, TERM])
def test_cancellation(session, exc, q):
    state = session.retrieval_state.return_value
    state.unfold_syntax.side_effect = state.semantic_knn_counted.side_effect = exc
    with pytest.raises(asyncio.CancelledError):
        run(session, q)


def test_filter_quit(session):
    setup_path(session, "filter")
    quit_info = model.TechnicalFailure(detail="stop")
    session.launch_interaction.side_effect = model.SessionQuit(quit_info)
    assert run(session, EXACT, FIRST) == ("stop", True)
    session.settle_quit.assert_called_once_with(quit_info)


def test_failure_reading_filter_candidates(session):
    setup_path(session, "filter")
    session.launch_interaction = AsyncMock(return_value=[hit("first", "result", 0.9).entity])
    text, error = run(session, BAD, FIRST)
    assert not error and "XML_BODY" in text and "Query: first\n  - first" in text
    assert "Exhaustive search" not in text


def test_shared_render_failure_is_not_a_query_warning(session, monkeypatch):
    monkeypatch.setattr(retrieval, "_render_fetched_entities",
                        AsyncMock(side_effect=model.IsabelleError(["render"], None)))
    assert run(session, TERM, FIRST) == ("render", True)


def test_unexpected_failure_settles_quit(session):
    session.runtime.debug = False
    session.retrieval_state().semantic_knn_counted.side_effect = RuntimeError("boom")
    text, error = run(session, TERM, FIRST)
    assert error and "UNEXPECTED ERROR" in text
    assert isinstance(session.settle_quit.call_args.args[0], model.TechnicalFailure)
