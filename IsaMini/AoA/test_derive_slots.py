"""Derive's positional discharge through lookup, refresh, rendering and packing."""
import asyncio
from unittest.mock import AsyncMock, Mock, call

from IsaMini.AoA import model as m
from IsaMini.AoA.test_user_operations import bare_session


def derive(slots, *replies):
    bare_session().role = m.Role_Major()
    callback = AsyncMock(side_effect=replies)
    state = m.Minilang_State(Mock(callback=callback), "$init")
    state._initialized = True
    state.execute = AsyncMock()
    parent = Mock(id="1", _depth=0, _subgoal_level=0)
    parent._resulting_state_of_child.return_value = m.Minilang_State.assign(state)
    op = m.Derive.gen_single({
        "rule": {"name": "rule1"}, "result_name": "result",
        "discharging_facts": slots})
    return op.factory(m.NodeConfig("1", state, parent)), callback


def found(name, prop):
    return ((name, [prop], [], [], False), None)


def printed_slots(node):
    text = node.print_string(0).split("discharging facts:\n")[1]
    return [line.strip() for line in text.splitlines() if line.strip().startswith("- ")]


def test_positional_discharge():
    f = {"name": "f", "discharge": [None, {"name": "h"}, None], "flip": True}
    slots = [None, f, None, None, f, None]
    rule = found("rule1", "R")
    node, callback = derive(slots, [rule, found("f", "B"), found("f", "E")],
                            [rule, found("f", "B2"), found("f", "E2")])
    assert slots == [None, f, None, None, f, None]
    assert node.discharging_facts == slots[:-1]
    pending = "- name: f (pending)"
    assert printed_slots(node) == ["- _", pending, "- _", "- _", pending]
    packed = ("f[Minilang.xOF _ h, xsymmetric]", None, None)
    for suffix in ("", "2"):
        asyncio.run(node._refresh_me_alone(False))
        assert printed_slots(node) == [
            "- _", "- f[OF _ h, symmetric]: B" + suffix,
            "- _", "- _", "- f[OF _ h, symmetric]: E" + suffix]
        assert node.assemble()[0].pack() == (
            "SPECIALIZE", ("result", ("rule1", None, None), [],
                           [None, packed, None, None, packed]))
    queries = [(int(m.EntityKind.THEOREM), n) for n in ("rule1", "f", "f")]
    assert callback.await_args_list == [call("IsaMini.retrieve_entity", ("$init", queries))] * 2


def test_all_skipped_is_empty():
    node, _ = derive([None, None], [found("rule1", "R")])
    asyncio.run(node._refresh_me_alone(False))
    assert "discharging facts:" not in node.print_string(0)
    assert node.assemble()[0].pack()[1][3] == []


def test_missing_discharge_after_gap():
    node, _ = derive([None, {"name": "missing"}], [found("rule1", "R"), (None, None)])
    asyncio.run(node._refresh_me_alone(False))
    assert node.status.reason.reason == 'Fact "missing" not found'
    node.ml_state.execute.assert_not_awaited()
