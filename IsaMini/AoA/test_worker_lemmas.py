"""Offline tests of the boundary between the current proof tree and MePo."""
from unittest.mock import AsyncMock, Mock

import pytest
from Isabelle_RPC_Host import IsabelleError, IsabelleInterrupt

from IsaMini.AoA import model as m, worker_lemmas as wl
from IsaMini.AoA.test_delegatable_target import child, tree

pytestmark = pytest.mark.asyncio


def fact(name, *, local=False, discharge=None):
    spec = m.FactByName(name=name)
    if discharge:
        spec["discharge"] = discharge
    return m.IsabelleFact_Presented(
        name, m.IsaTerm.from_agent(name), spec, [m.IsaTerm.from_agent("P")], is_local=local)


async def test_pool_tracks_live_tree_and_discharge_scope():
    session, first = tree()
    step = child(first, m.Obvious, {"facts": []})
    step.fact_refs = [fact("a", discharge=[{"name": "b", "discharge": [None, {"name": "c"}]}]),
                      fact("IH", local=True), fact("a")]
    step.ml_state._initialized = True
    resolved = AsyncMock(return_value=[
        m.RetrievedEntity(fact("b", local=True), 1., None),
        m.RetrievedEntity(fact("c"), 1., None)])
    step.ml_state.retrieve_entities_by_name = resolved
    step.resulting_state().messages = [m.unpack_message((23, ["d(2)", "a"]), None)]
    assert await wl.candidates(session.root) == ["a", "c", "d(2)"]
    resolved.assert_awaited_once_with(["b", "c"])
    step.status = m.EVALUATION_CACNCELLED
    assert not await wl.candidates(session.root)
    first.sub_nodes.clear()
    assert not await wl.candidates(session.root)


async def test_deferred_define_obligations_and_dispatcher_exclusions(monkeypatch):
    session, first = tree()
    block = child(first, m.Define, {"name": "f", "equations": ["f x = x"]})
    for _ in range(2):
        child(block, m.GoalNode, False, True)
    assert block._opened_count == 0
    state = block._state_after_beginning()
    state._initialized = True
    rpc = AsyncMock(return_value=["B(2)"])
    state.connection = Mock(callback=rpc)
    role = m.Role_Worker(target=block, useful_lemmas=["A"])
    monkeypatch.setattr(wl, "candidates", AsyncMock(return_value=["A", "B"]))
    assert await wl.recommend(session, state, role, 0) == []
    rpc.assert_not_awaited()
    assert await wl.recommend(session, state, role, 3) == ["B(2)"]
    rpc.assert_awaited_once_with("IsaMini.mepo_used_facts", (state.name, ["A", "B"], ["A"], 3, 2))
    rpc.side_effect = IsabelleError(["unavailable"], None)
    assert await wl.recommend(session, state, role, 3) == []
    rpc.side_effect = IsabelleInterrupt(["interrupted"], None)
    with pytest.raises(IsabelleInterrupt):
        await wl.recommend(session, state, role, 3)
