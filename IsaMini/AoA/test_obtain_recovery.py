"""Repair a nested Obtain without replacing its enclosing case."""
from copy import deepcopy
from unittest.mock import AsyncMock

import pytest

from IsaMini.AoA import model as m
from IsaMini.AoA.test_branch_exhaustiveness import branch, build, session
from IsaMini.AoA.test_edit_input import obvious

Status = m.EvaluationStatus.Status


def obtain(*constraints):
    return dict(operation="Obtain", variables=[dict(name="x", type="nat")],
                constraints=list(constraints))


def binding(**extra):
    return dict(name="rec", statement=dict(conclusion="x = 0"), **extra)


@pytest.mark.parametrize("statement", [
    "x = 0", dict(isabelle="x = 0"), dict(conclusion="x = 0"),
    dict(isabelle="x = 0", conclusion="x = 0"),
])
def test_short_statement_uses_conclusion_in_both_commands(session, statement):
    original = deepcopy(statement)
    expected = dict(english="", conclusion="x = 0")
    node = build(obtain(dict(name="h", statement=statement)))
    assert node.constraints[0]["statement"] == expected
    arg = branch()
    arg["cases"][0]["statement"] = statement
    split = build(arg)
    assert split.cases[0]["statement"] == expected
    assert split._disjuncts()[0] == "x = 0"
    assert statement == original


def test_misplaced_steps_remain_addressable(session):
    step = dict(operation="Have", name="later", statement=dict(conclusion="x < 1"),
                proof=[obvious("rec")])
    node = build(obtain(binding(proof=[obvious("h")]), step))
    error = node.beginning_opr()
    assert isinstance(error, m.FailureReason)
    assert "constraints[0].proof" in error.reason and "Obtain.proof" in error.reason
    assert "constraints[1]" in error.reason
    with pytest.raises(m.InternalError):
        node.assemble()
    assert isinstance(build(obtain(binding())).beginning_opr(), m.Minilang_Operation)


def test_long_statement_in_both_commands(session):
    long = dict(for_any=[dict(name="a", type="nat"), dict(name="b")],
                premises=[dict(name="h", term="P a ⟹ Q a"), dict(name="k", term="R b")],
                conclusion="S a b x")
    saved = deepcopy(long)
    prop = "⋀(a :: nat) b. (P a ⟹ Q a) ⟹ (R b) ⟹ S a b x"
    node = build(obtain(binding(), dict(name="rule", statement=long)))
    assert [c["statement"]["conclusion"] for c in node.constraints] == ["x = 0", prop]
    arg = branch()
    arg["cases"][0]["statement"] = long
    split = build(arg)
    assert split._disjuncts()[0] == prop
    assert "1" in split._supplied_proofs
    assert long == saved
    assert node.beginning_opr() == node.beginning_opr()
    assert split.beginning_opr() == split.beginning_opr()


@pytest.mark.parametrize("malformed", [
    dict(for_any=[dict(type="nat")]), dict(premises=[dict(name="p")]),
    dict(premises="A"), dict(isabelle="False"),
])
def test_invalid_long_statement_never_loses_fields(malformed):
    arg = dict(conclusion="True", **malformed)
    saved = deepcopy(arg)
    with pytest.raises(m.ArgumentError):
        m.validate(m.ShortStatement, arg, "constraints[1].statement")
    assert arg == saved


@pytest.mark.asyncio
async def test_preparation_error_keeps_parent_ready_for_amend(session):
    parent = build(obtain(binding()))
    child = build(obtain(binding()))
    child.parent = parent
    parent.sub_nodes = [child]
    parent._refresh_the_beginning_opr = AsyncMock(return_value=None)
    parent._skip_proof = AsyncMock()
    child.ml_state.clone = AsyncMock()
    child._prepare_beginning_opr = AsyncMock(side_effect=m.IsabelleError(["bad statement"], None))
    await parent._refresh_me_alone(False)
    assert child.status.status == Status.FAILURE
    assert "bad statement" in child.status.reason.reason
    assert parent.status.status == Status.SUCCESS
    assert not parent._body_subnodes_succeeded
    assert parent._can_continue_before_child(child)
    assert not parent.is_proof_finished()
    parent._skip_proof.assert_awaited_once()
    child._refresh_the_beginning_opr = AsyncMock(return_value=None)
    child._refresh_footer = AsyncMock(return_value=None)
    child._auto_intro_after_me = AsyncMock()
    parent._refresh_footer = AsyncMock(return_value=None)
    await parent._refresh_me_alone(False)
    assert child.status.status == Status.SUCCESS
    assert parent._body_subnodes_succeeded


@pytest.mark.asyncio
@pytest.mark.parametrize("where", ["_prepare_beginning_opr", "can_operate_on_schematic_goal", "_execute_opr"])
async def test_interrupt_is_not_a_statement_error(session, where):
    node = build(obtain(binding()))
    node.can_operate_on_schematic_goal = AsyncMock(return_value=None)
    setattr(node, where, AsyncMock(side_effect=m.IsabelleInterrupt([], None)))
    with pytest.raises(m.IsabelleInterrupt):
        await node._refresh_me_alone(False)


@pytest.mark.parametrize("key", ["operation", "op"])
def test_misplaced_branch_step_is_not_a_case(session, key):
    arg = branch()
    arg["cases"][0][key] = "Have"
    error = build(arg).beginning_opr()
    assert isinstance(error, m.FailureReason)
    assert "cases[0]" in error.reason
    assert isinstance(build(branch()).beginning_opr(), m.Minilang_Operation)


@pytest.mark.parametrize("names", [["x y"], ["x", "x"]])
def test_each_fix_binds_one_distinct_variable(names):
    with pytest.raises(m.ArgumentError, match="for_any"):
        m.validate(m.ShortStatement, dict(conclusion="True", for_any=[
            dict(name=name) for name in names]), "statement")


def test_flat_constraints_keep_quantification(session):
    node = build(obtain(dict(name="h", isabelle="x = y", for_any=[dict(name="y")],
                             premises=[dict(name="p", term="y = x")])))
    assert node.constraints[0]["statement"]["conclusion"] == "⋀y. (y = x) ⟹ x = y"


@pytest.mark.asyncio
async def test_clone_error_after_execution_is_not_a_statement_error(session):
    session.shown_HAVE_fact_names = {}
    raw = obtain(binding())
    raw["proof"] = [dict(operation="Have", name="h", statement=dict(english="", conclusion="True")), obvious("h")]
    node = build(raw)
    node.can_operate_on_schematic_goal = AsyncMock(return_value=None)
    node._execute_opr = AsyncMock()
    first = AsyncMock()
    node._state_before_ending_.clone = AsyncMock(side_effect=[first, m.IsabelleError(["clone failed"], None)])
    with pytest.raises(m.IsabelleError, match="clone failed"):
        await node._refresh_me_alone(False)
    node._execute_opr.assert_awaited_once()
    first.reset.assert_awaited_once()
    assert len(node._proof) == 2 and not node.sub_nodes
    node._state_before_ending_.clone = AsyncMock(side_effect=[m.Minilang_State.assign(node.ml_state) for _ in range(2)])
    await node._refresh_the_beginning_opr()
    assert node._proof is None and len(node.sub_nodes) == 2
    assert isinstance(node.sub_nodes[1], m.Obvious)


@pytest.mark.asyncio
async def test_failed_child_factory_releases_only_attempted_clone(session):
    raw = obtain(binding())
    raw["proof"] = [dict(operation="Have", name="h", statement=dict(english="", conclusion="True")), obvious("h")]
    node = build(raw)
    state = AsyncMock()
    node._state_before_ending_.clone = AsyncMock(return_value=state)
    session._depth_limit = node._depth
    failure = await node._attach_proof(False)
    assert "depth" in failure.reason and not node.sub_nodes
    node._state_before_ending_.clone.assert_awaited_once()
    state.reset.assert_awaited_once()


@pytest.mark.asyncio
async def test_interrupted_attachment_does_not_reenter_closed_channel(session):
    session.auto_intro_nodes = []
    raw = obtain(binding())
    raw["proof"] = [obvious("h")]
    node = build(raw)
    source = node._state_before_ending_
    source.decide_auto_intro = AsyncMock(return_value=True)
    first = AsyncMock()
    source.clone = AsyncMock(side_effect=[first, m.IsabelleInterrupt([], None)])
    with pytest.raises(m.IsabelleInterrupt):
        await node._attach_proof(True)
    assert not node.sub_nodes and node._proof
    assert not session.auto_intro_nodes
    first.reset.assert_not_awaited()
