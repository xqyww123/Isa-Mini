"""A rendered entity's definition is looked up by the entity's kind and name in the
retrieval state's context: the Useful-lemmas path (`retrieve_entities_by_name` then
`_render_fetched_entities`) hands both to `_definition_of_name`, and
`_format_fetched_entity` never fetches one for a proof method or a theorem
collection.  A fake connection; no Isabelle, no LLM.
Run with  python -m pytest contrib/Isa-Mini/IsaMini/AoA/test_definition_position.py
"""
import asyncio
from io import StringIO
from types import SimpleNamespace

import pytest

from Isabelle_RPC_Host.position import IsabellePosition
from Isabelle_RPC_Host.universal_key import EntityKind

POS = ("/a/T.thy", 7, 120)
SOURCE = 'definition foo :: nat where "foo = 0"'


class FakeConnection:
    """Answers IsaMini.retrieve_entity with a display and (uk, POS) per name."""

    async def callback(self, name, arg):
        assert name == "IsaMini.retrieve_entity", name
        _, entities = arg
        return [((n, ["foo = 0"], ["simp"], [], False), (b"\x01" * 32, POS), None)
                for _, n in entities]


@pytest.fixture
def world(monkeypatch):
    from IsaMini.AoA import model, retrieval
    state = model.Minilang_State(FakeConnection(), "s0")
    session = SimpleNamespace(seen_abbreviations=set(), seen_commands={},
                              retrieval_state=lambda: state)
    asked: list[tuple[EntityKind, str, object]] = []

    async def definition_of_name(connection, kind, name, ctxt=None):
        asked.append((kind, name, ctxt))
        return (SOURCE, IsabellePosition(0, 100, "/a/T.thy"))

    monkeypatch.setattr(retrieval, "_definition_of_name", definition_of_name)
    return model, retrieval, state, session, asked


def test_useful_lemmas_path_looks_up_by_kind_and_name(world):
    _, retrieval, state, session, asked = world
    entities = asyncio.run(state.retrieve_entities_by_name(["foo_def"]))
    buf = StringIO()
    asyncio.run(retrieval._render_fetched_entities(session, state, entities, buf))
    assert asked == [(EntityKind.THEOREM, "foo_def", "s0")]
    assert SOURCE in buf.getvalue()


@pytest.mark.parametrize("kind, position, fetched", [
    (EntityKind.CONSTANT, IsabellePosition(7, 120, "/a/T.thy"), True),
    (EntityKind.CONSTANT, None, True),
    (EntityKind.METHOD, IsabellePosition(7, 120, "/a/T.thy"), False),
    (EntityKind.THEOREM_COLLECTION, IsabellePosition(7, 120, "/a/T.thy"), False),
])
def test_no_definition_for_methods_or_collections(world, kind, position, fetched):
    model, retrieval, state, session, asked = world
    info = (model.IsaTerm.from_isabelle("foo"), [], [], [], False)
    f = state._make_retrieved_entity(kind, "T.foo", info, 0.5, None, position=position)
    asyncio.run(retrieval._format_fetched_entity(f, StringIO(), session=session,
                                                 ml_state=state, def_info=True))
    assert asked == ([(kind, "T.foo", "s0")] if fetched else [])
