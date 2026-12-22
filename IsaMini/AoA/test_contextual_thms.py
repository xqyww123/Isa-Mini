"""Run the real candidate merge with offline RPC, records and vector scoring."""
import asyncio
from collections import defaultdict
from types import SimpleNamespace
from typing import cast
from unittest.mock import AsyncMock

import pytest

from Isabelle_RPC_Host.universal_key import EntityKind
from Isabelle_Semantic_Embedding import links
from IsaMini.AoA import model


def key(i, kind=EntityKind.THEOREM):
    return bytes(16) + bytes([int(kind)]) + bytes([i]) * 15


COMMON, LOCAL = (key(1), r"ln_zero_\<alpha>"), (key(2), r"ln_zero_local_\<alpha>")
ASSMS = [(key(i + 2), f"assms({i})") for i in range(1, 6)]
EXP = key(8, EntityKind.EXPERIENCE)
TACTIC = key(9, EntityKind.METHOD)


class FakeConnection:
    def __init__(self):
        self.request_state = {}
        self.enumerated = []
        self.filtered = [LOCAL]
        self.calls = []
        self.store = SimpleNamespace(
            connection=self, topk=AsyncMock(return_value=[]),
            _get_reranker=AsyncMock(return_value=None),
            _experience_hits=AsyncMock(return_value={EXP: 1.0}),
            emb_provider=SimpleNamespace(default_score=0.1, default_local_score=0.5,
                embed=AsyncMock(return_value=SimpleNamespace(vectors=[None]))))
        self.store.lookup = model.Semantic_Vector_Store.lookup.__get__(self.store)

    async def semantic_vector_store(self):
        return self.store

    async def callback(self, name, arg):
        if name == "Semantic_Store.excluded_theory_names":
            return ["Pure"]
        if name == "Semantic_Store.links":
            return []
        if name == "IsaMini.contextual_thms":
            self.calls.append((name, arg))
            return [COMMON, LOCAL, *ASSMS]
        if name == "IsaMini.filtered_contextual_thms":
            self.calls.append((name, arg))
            if isinstance(self.filtered, Exception):
                raise self.filtered
            return self.filtered
        if name == "Context.theorems":
            self.enumeration_args = arg
            return (list(range(len(self.enumerated))),
                    [(uk, nm, False, i) for i, (uk, nm) in enumerate(self.enumerated)], [])
        if name == "Context.methods":
            return [], [], []
        if name == "key_of_theorems":
            return 1, [COMMON]
        if name == "IsaMini.retrieve_entity":
            return [((nm, [], [], [], True), None) for _, nm in arg[1]]
        raise AssertionError(name)

    def query(self, query="logarithm", k=10, kinds=(EntityKind.THEOREM,), **kw):
        state = model.Minilang_State(cast(model.Connection, self), "$7")
        results, warnings, total = asyncio.run(state.semantic_knn_counted(query, k, list(kinds), **kw))
        assert not warnings
        return [(r.entity.full_name, r.score) for r in results], total


@pytest.fixture
def conn(monkeypatch):
    runtime = model.Runtime(tactics=[
        ("zero", "Test.zero", "zero", False, TACTIC),
        ("other", "Test.other", "other", False, key(10, EntityKind.METHOD))])
    monkeypatch.setattr(model, "the_session", lambda: SimpleNamespace(runtime=runtime, enable_read_memory=True))
    monkeypatch.setattr(links, "Semantic_DB", defaultdict(lambda: None, {
        EXP: model.SemanticRecord(EntityKind.EXPERIENCE, "memory", None, None)}))
    return FakeConnection()


def test_filters_match_enumeration_before_ranking(conn):
    conn.enumerated = [COMMON]
    conn.filtered = [COMMON, LOCAL]
    assert conn.query(k=1, term_patterns=["_ ≤ _"], type_patterns=["nat ⇒ int"],
                      theories_include=["HOL"], name_contains=["Ln", "α"], target_type="int") == (
                          [(LOCAL[1], 0.5)], 2)
    filters = (["Pure"], [r"_ \<le> _"], [r"nat \<Rightarrow> int"], ["HOL"], ["Ln", r"\<alpha>"])
    assert conn.calls == [("IsaMini.filtered_contextual_thms", ("$7", filters))]
    assert conn.enumeration_args == ("$7", (None, False, *filters, -1, "", 0))
    assert conn.store.topk.call_args.args[1] == [COMMON[0], LOCAL[0]]


def test_local_only_and_no_match(conn):
    assert conn.query(name_contains=["ln", "zero"]) == ([(LOCAL[1], 0.5)], 1)
    conn.filtered = []
    assert conn.query(type_patterns=["int list"]) == ([], 0)
    assert conn.query(theories_include=["Absent"]) == ([], 0)
    conn.store.topk.assert_awaited_once()


def test_no_fallback_on_callback_error(conn):
    conn.filtered = ValueError("failed")
    with pytest.raises(ValueError, match="failed"):
        conn.query(term_patterns=["_ * _"])
    conn.store.topk.assert_not_awaited()


def test_unfiltered_uses_original_callback(conn):
    results, total = conn.query(target_type="nat")
    assert conn.calls == [("IsaMini.contextual_thms", "$7")]
    assert total == 7 and results == [(name, 0.5) for _, name in [COMMON, LOCAL, *ASSMS]]


def test_method_and_experience_tracks(conn):
    conn.store.topk.side_effect = [[], [(EXP, 0.9)]]
    assert conn.query(kinds=[EntityKind.THEOREM, EntityKind.METHOD, EntityKind.EXPERIENCE],
                      name_contains=["ZeRo"]) == (
                          [("memory", 0.9), (LOCAL[1], 0.5), ("Test.zero", 0.1)], 3)
    assert [call.args[1] for call in conn.store.topk.await_args_list] == [[LOCAL[0], TACTIC], [EXP]]


def test_pattern_and_exact_have_no_extra(conn):
    assert conn.query(None, name_contains=["zero"]) == ([], 0)
    assert conn.query(exact_name=COMMON[1]) == ([(COMMON[1], 1.0)], 1)
    assert not conn.calls
