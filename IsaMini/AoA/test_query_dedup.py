"""Offline direct search with the real summary, renderer and retrieval log payload."""
import asyncio
from unittest.mock import AsyncMock, Mock

import pytest

from IsaMini.AoA import retrieval
from IsaMini.AoA.model import EntityKind, IsaTerm, IsabelleEntity, RetrievedEntity


NAME = "ln_eq_zero_iff"
SEMANTIC = {"description": "logarithm", "kinds": ["theorem"]}
EXACT = {"exact_name": NAME}
OTHER = {"description": "other", "kinds": ["theorem"]}


def hit(name, expression, score):
    entity = IsabelleEntity(name, IsaTerm.from_agent(name), [IsaTerm.from_agent(expression)],
                            EntityKind.THEOREM, roles=["simp"])
    return RetrievedEntity(entity, score, None, suppress_def=score != 1.0)


@pytest.fixture
def session(monkeypatch):
    async def lookup(description, k, kinds, *, exact_name, **filters):
        if exact_name:
            hits = [hit(NAME, "full", 1.0), hit(NAME, "duplicate", 1.0)]
        elif description == "other":
            hits = [hit("other", "second", 0.8)]
        else:
            hits = [hit(NAME, "partial", 0.8), hit(NAME, "duplicate", 0.7)]
        return hits, [], len(hits)

    monkeypatch.setattr(retrieval, "_definition_of_name",
                        AsyncMock(return_value=("definition log_source", 1)))
    session = Mock(seen_entities=set(), seen_commands={1: "log_source"},
                   seen_manual_note=False, search_summary_count=0)
    session.retrieval_state.return_value.semantic_knn_counted = lookup
    return session


@pytest.mark.parametrize("queries", [
    [SEMANTIC, OTHER, EXACT], [EXACT, OTHER, SEMANTIC], [EXACT, OTHER, EXACT],
])
def test_exact_wins_in_first_position(session, queries):
    text = asyncio.run(retrieval._semantic_search_direct(session, queries))
    assert text.split("Query:", 1)[0].splitlines() == [
        f"- {NAME}: full", "  definition log_source", "- other: second"]
    assert text.count("1 new, 0 shown earlier") == 3
    session.log_retrieval.assert_called_once()
    assert session.log_retrieval.call_args.args[1] == [f"{NAME}: full", "other: second"]


@pytest.mark.parametrize("queries", [[EXACT, SEMANTIC, EXACT], [SEMANTIC, EXACT, EXACT]])
def test_seen_before_and_repeated_exact(session, queries):
    first = asyncio.run(retrieval._semantic_search_direct(session, [SEMANTIC]))
    assert first.startswith(f"- {NAME}: partial\n1 new, 0 shown earlier")
    session.log_retrieval.reset_mock()
    repeated = asyncio.run(retrieval._semantic_search_direct(session, [SEMANTIC]))
    assert repeated.startswith("0 new, 1 shown earlier")
    session.log_retrieval.assert_not_called()

    mixed = asyncio.run(retrieval._semantic_search_direct(session, queries))
    assert mixed.split("Query:", 1)[0].splitlines() == [f"- {NAME}: full", "  definition log_source"]
    assert mixed.count("1 new, 0 shown earlier") == 2
    assert "Query: logarithm\n  0 new, 1 shown earlier" in mixed
    session.log_retrieval.assert_called_once()
    assert session.log_retrieval.call_args.args[1] == [f"{NAME}: full"]
