"""The Branch exhaustiveness goal precedes, and is independent of, the cases."""
from unittest.mock import AsyncMock, Mock

import pytest
from jsonschema import Draft202012Validator

from IsaMini.AoA import mcp_http_server as mcp, model
from IsaMini.AoA.test_edit_input import edit, obvious
from IsaMini.AoA.test_session_quit import make_session


def branch(**kwargs):
    return dict(operation="Branch", thought="Compare x with zero.", cases=[
        dict(name="pos", statement=dict(english="positive", conclusion="x > 0"), proof=[obvious("pos")]),
        dict(name="neg", statement=dict(english="negative", conclusion="x < 0")),
        dict(name="zero", statement=dict(english="zero", conclusion="x = 0"), proof=[obvious("zero")]),
    ], **kwargs)


@pytest.fixture
def session():
    s = make_session()
    s.age = 1
    s._depth_limit = 100
    token = model._session_var.set(s)
    try:
        yield s
    finally:
        model._session_var.reset(token)


def build(arg):
    parsed, = model.Parse_Op_List([arg], "proof_operations")
    return parsed.factory(model.NodeConfig("1", Mock(), None))


def test_schema(session):
    session.runtime.gen_english = session.runtime.gen_thought = True
    raw = mcp._edit_schema_for(session.runtime)
    short = raw["$defs"]["ShortStatement"]
    assert set(short["properties"]) == set(short["required"]) == {"english", "conclusion"}
    properties = raw["$defs"]["Branch"]["properties"]
    assert list(properties)[-2:] == ["cases", "exhaustiveness_proof"]
    description = "Prove that the cases cover all possibilities. Default: Obvious."
    assert properties["exhaustiveness_proof"]["description"] == description
    validator = Draft202012Validator(raw)
    for op in (branch(), branch(exhaustiveness_proof=[]),
               branch(exhaustiveness_proof=[branch(exhaustiveness_proof=[obvious()])])):
        validator.validate(edit([op]))
        validator.validate({"edits": [edit([op])]})
    assert not validator.is_valid(edit([branch(exhaustiveness_proof="bogus")]))
    flat = mcp._flatten_edit_schema(raw)
    for schema in (flat, mcp._merge_edit_operations_schema(flat)):
        op = branch(exhaustiveness_proof=obvious("trichotomy"))
        normalized = mcp.normalize_edit(session, edit([op]), flat=True)
        Draft202012Validator(schema).validate(normalized)
        assert mcp.normalize_edit(session, normalized)["proof_operations"][0]["exhaustiveness_proof"] == [obvious("trichotomy")]


@pytest.mark.parametrize("kwargs, facts", [
    ({}, []), ({"exhaustiveness_proof": None}, []),
    ({"exhaustiveness_proof": []}, None),
    ({"exhaustiveness_proof": [obvious("trichotomy")]}, ["trichotomy"]),
])
def test_partial_cases_keep_indices(session, kwargs, facts):
    node = build(branch(**kwargs))
    node.sub_nodes = [node._new_goal_node(i, Mock()) for i in range(4)]
    node._pre_match_proofs()
    actual = [g._pending_proof[0].raw["facts"] if g._pending_proof else None for g in node.sub_nodes]
    assert actual == [None if facts is None else obvious(*facts)["facts"],
                      obvious("pos")["facts"], None, obvious("zero")["facts"]]


def test_repair_only_bad_exhaustiveness(session):
    skipped = []
    raw = edit([branch(exhaustiveness_proof={"steps": [{}]})])
    args = mcp.normalize_edit(session, raw, skipped=skipped)
    assert skipped[0].route == (0, "0")
    node = build(args["proof_operations"][0])
    assert set(node._supplied_proofs) == {"1", "3"}
    zero = node._new_goal_node(0, Mock())
    node.sub_nodes = [zero]
    zero.should_I_show_pending_goal = Mock(return_value=(Mock(), "1.0.1"))
    session.root = Mock()
    session.root.locate_node.return_value = zero
    assert skipped[0].message(Mock(committed=[node]), session).endswith("Fill step 1.0.1.")


@pytest.mark.asyncio
@pytest.mark.parametrize("automatic", [False, True])
async def test_failed_default_leaves_open_slot_without_retry(session, monkeypatch, automatic):
    node = build(branch(**({} if automatic else {"exhaustiveness_proof": [obvious()]})))
    goal = node._new_goal_node(0, Mock())
    node.sub_nodes = [goal]
    node._pre_match_proofs()
    leaf = goal._pending_proof[0].factory(model.NodeConfig("1", Mock(reset=AsyncMock()), goal))
    goal._pending_proof = None
    goal.sub_nodes = [leaf]
    goal._obvious_failures = {frozenset(): model.FailureReason("search failed")}
    monkeypatch.setattr(model.SubgoalMaker, "_refresh_me_alone", AsyncMock())
    node.status = model.EvaluationStatus.Success(0)
    # First success, then a failure when refreshing the cached leaf.
    leaf.status = model.EvaluationStatus.Success(0)
    await node._refresh_me_alone(False)
    assert goal.sub_nodes == [leaf]
    leaf.status = model.EvaluationStatus.Failure(0, model.FailureReason("search failed"))
    await node._refresh_me_alone(False)
    assert goal.sub_nodes == ([] if automatic else [leaf])
    if automatic:
        assert not goal._obvious_failures
        assert not node._supplied_proofs.get("0")
        leaf.ml_state.reset.assert_awaited_once()
        # A later manual edit, even a failed one, must not be dropped.
        goal._obvious_failures = {}
        replacement = model.Obvious(model.NodeConfig("1", Mock(), goal), {"facts": []})
        replacement.status = leaf.status
        goal.sub_nodes = [replacement]
        await node._refresh_me_alone(False)
        assert goal.sub_nodes == [replacement]


@pytest.mark.asyncio
@pytest.mark.parametrize("kwargs", [{}, {"exhaustiveness_proof": []}, {"exhaustiveness_proof": "GivenLater"}])
async def test_amend_renamed_assumption_keeps_exhaustiveness(session, monkeypatch, kwargs):
    old = build(branch(exhaustiveness_proof=[obvious("custom")]))
    zero = old._new_goal_node(0, Mock())
    old.sub_nodes = [zero]
    old._pre_match_proofs()
    manual = zero._pending_proof[0].factory(model.NodeConfig("1", Mock(), zero))
    zero.sub_nodes = [manual]
    arg = branch(**kwargs)
    arg["cases"][0]["name"] = "positive"
    replacement = build(arg)
    await replacement._amend_from(old)
    monkeypatch.setattr(model.SubgoalMaker, "_refresh_the_beginning_opr", AsyncMock(return_value=None))
    new_zero = replacement._new_goal_node(0, Mock())
    replacement.sub_nodes = [new_zero]
    await replacement._refresh_the_beginning_opr()
    replacement._pre_match_proofs()
    assert new_zero._pending_proof[0].factory(model.NodeConfig("1", Mock(), new_zero)) is manual
