"""Proof shapes from the heap case and adversarial variants at edit boundaries."""
import copy
import json
from unittest.mock import AsyncMock, Mock

import pytest
from jsonschema import Draft202012Validator

from IsaMini.AoA import mcp_http_server as mcp, model
from IsaMini.AoA.edit_schema import load_schema
from IsaMini.AoA.test_session_quit import make_session


def obvious(*names):
    return {"operation": "Obvious", "facts": [{"name": n} for n in names]}


def split():
    return {"operation": "CaseSplit", "thought": "Split the heap list.",
            "target_isabelle_term": "h", "proofs": [
                {"case_name": "Nil", "body": {"steps": [obvious("fact2")]}},
                {"case_name": "Cons", "body": {"steps": [obvious("fact0", "fact1")]}}]}


def edit(ops):
    return {"action": "fill", "target_step": "goal1.1", "proof_operations": ops}


@pytest.fixture
def session(monkeypatch):
    s = make_session()
    s.warnings = []
    monkeypatch.setattr(s, "_log_meta", Mock())
    s._owned_tasks = set()
    s.root = Mock(fill=AsyncMock(return_value=Mock(failure=None, committed=[])))
    s._edit_verdict = lambda step, action: (model.EditVerdict.OK, None)
    s.refresh_YAML = Mock()
    s.log_proof_tree_snapshot = Mock()
    s._session_edit_count = 0
    s._depth_limit_exceeded = False
    monkeypatch.setattr(mcp.P, "edit_message", AsyncMock(return_value=("ok", False)))
    return s


@pytest.mark.parametrize(("operation", "label"), [("CaseSplit", "Case-split"), ("Induction", "Induction")])
def test_optional_rule(session, operation, label):
    session.runtime.gen_thought = True
    schema = mcp._edit_schema_for(session.runtime)
    flat = mcp._flatten_edit_schema(schema)
    node = schema["$defs"][operation]
    assert "rule" not in node["required"]
    assert node["properties"]["rule"] == {
        "description": f"{label} rule. Omit for auto-pick.",
        "anyOf": [{"$ref": "#/$defs/FactByName"}, {"$ref": "#/$defs/FactByDescription"}]}
    case = {"operation": operation, "thought": "Split the list.", "target_isabelle_term": "xs"}
    if operation == "Induction":
        case["variables"] = []
    legacy = edit([dict(case, rule="default")])
    for variant in (schema, flat, mcp._merge_edit_operations_schema(flat),
                    load_schema("cc_edit_flat.json")):
        validator = Draft202012Validator(variant)
        validator.validate(edit([case]))
        for rule in ({"name": "list.exhaust"}, {"english": "list cases"}):
            validator.validate(edit([dict(case, rule=rule)]))
        assert not validator.is_valid(legacy)
        assert mcp.normalize_edit(session, legacy, flat="$defs" not in variant) == edit([case])
    assert legacy["proof_operations"][0]["rule"] == "default"


@pytest.mark.parametrize("operation", ["CaseSplit", "Induction"])
def test_shared_case_proofs(session, operation):
    session.runtime.gen_thought = True
    model.bind_session_context(session)
    op = dict(split(), operation=operation, proofs=[
        {"case_name": "Nil", "body": []},
        {"case_name": "Cons", "case_variables": ["x", "xs"], "premise_name": "h",
         "body": [obvious("h")]}])
    if operation == "Induction":
        op["variables"] = []
    raw = mcp._edit_schema_for(session.runtime)
    props = raw["$defs"][operation]["properties"]
    assert props["proofs"] == {"$ref": "#/$defs/CaseProofs"}
    assert props["simplify"]["default"] is True
    assert props["simplify"]["description"] == "Whether to simplify each case using its premises. Default: true."
    flat = mcp._flatten_edit_schema(raw)
    for schema in (raw, flat, mcp._merge_edit_operations_schema(flat), load_schema("cc_edit_flat.json")):
        validator = Draft202012Validator(schema)
        legacy = edit([dict(op, proofs="GivenLater")])
        assert not validator.is_valid(legacy)
        normalized = mcp.normalize_edit(session, legacy, flat=schema is not raw)
        assert "proofs" not in normalized["proof_operations"][0]
        validator.validate(normalized)
        args = mcp.normalize_edit(session, edit([op]), flat=schema is not raw)
        validator.validate(args)
        if "edits" in schema["properties"]:
            validator.validate({"edits": [args]})
        assert mcp.normalize_edit(session, args) == edit([op])
    nested = dict(op, proofs=[{"case_name": "Cons", "body": [op]}])
    Draft202012Validator(raw).validate(edit([nested]))
    parsed, = model.Parse_Op_List([nested], "proof_operations")
    assert parsed.raw["proofs"][0]["body"][0] == op


@pytest.mark.parametrize("operation", ["CaseSplit", "Induction"])
def test_flat_deferred_amend_inherits_case(session, operation):
    op = dict(split(), operation=operation, proofs=[
        {"case_name": "Nil", "body": "GivenLater"},
        {"case_name": "Cons", "premise_name": "h", "body": obvious("h")}])
    if operation == "Induction":
        op["variables"] = []
    args = dict(edit([op]), action="amend")
    sdk = mcp.normalize_edit(session, args, flat=True)
    normalized = mcp.normalize_edit(session, sdk)
    assert normalized["proof_operations"][0]["proofs"] == [
        {"case_name": "Cons", "premise_name": "h", "body": [obvious("h")]}]
    deferred = copy.deepcopy(sdk)
    deferred["proof_operations"][0]["proofs"][1]["body"] = "GivenLater"
    assert mcp.normalize_edit(session, deferred)["proof_operations"][0]["proofs"] == [
        {"case_name": "Cons", "premise_name": "h", "body": []}]
    op["proofs"][1]["case_name"] = "Nil"
    with pytest.raises(model.ArgumentError, match="duplicate case_name"):
        mcp.normalize_edit(session, args)


@pytest.mark.parametrize("missing", [None, "", "  "])
@pytest.mark.parametrize("operation", ["CaseSplit", "Induction"])
def test_case_nullable_bindings_and_autopick(session, missing, operation):
    session.runtime.gen_thought = True
    from IsaMini.AoA.driver_openai_api import _flatten_edit_schema_deepseek
    plain = dict(split(), operation=operation, simplify=True)
    if operation == "Induction":
        plain["variables"] = []
    case = dict(copy.deepcopy(plain), rule=None)
    case["proofs"][0].update(premise_name=missing, case_variables=None)
    normalized = mcp.normalize_edit(session, edit([case]))
    assert normalized == mcp.normalize_edit(session, edit([plain]))
    schema = _flatten_edit_schema_deepseek(mcp._edit_schema_for(session.runtime))
    op = next(op for op in schema["properties"]["proof_operations"]["items"]["anyOf"]
              if op["properties"]["operation"]["enum"] == [operation])
    del case["proofs"]
    Draft202012Validator(op).validate(case)
    assert op["properties"]["simplify"]["description"] == (
        "Whether to simplify each case using its premises. Default: true.")


def test_deferred_binding_keeps_matching_body():
    node = object.__new__(model.CaseSplit)
    body = [Mock()]
    variables = [model.IsaTerm.from_agent("xs")]
    node._supplied_proofs = {
        "cons": model._SuppliedProof(None, [], "new_h"),
        model.PREFIX_OLD + "Cons": model._SuppliedProof(variables, body, "old_h")}
    entry = node._take_proof("cons", "Cons")
    assert entry.body is body and entry.variables is variables and entry.premise_name == "new_h"


@pytest.mark.asyncio
async def test_heap(session):
    model.bind_session_context(session)
    args = edit([split()])
    before = copy.deepcopy(args)
    assert await mcp._edit_tool_logic(session, args) == ("ok", False)
    assert args == before
    parsed, = session.root.fill.await_args.args[1]
    bodies = [case["body"] for case in parsed.raw["proofs"]]
    assert bodies == [[obvious("fact2")], [obvious("fact0", "fact1")]]
    assert session._log_meta.call_count == 1


@pytest.mark.asyncio
@pytest.mark.parametrize("wrapper", ["steps", "operations", "proof_operations", "my_proof"])
async def test_recursive_wrapper(session, wrapper):
    model.bind_session_context(session)
    op = {"operation": "SplitConjs", "proofs": [
        {wrapper: [{"op": "Obvious", "facts": []}]}, json.dumps(split()), []]}
    args = edit(json.dumps({wrapper: [op]}))
    assert await mcp._edit_tool_logic(session, args) == ("ok", False)
    parsed, = session.root.fill.await_args.args[1]
    a, b, c = parsed.raw["proofs"]
    assert a == [obvious()] and c == []
    assert b[0]["proofs"][0]["body"] == [obvious("fact2")]


@pytest.mark.asyncio
@pytest.mark.parametrize("bad", [
    {"op": "Obvious", "facts": [], "steps": [{"operation": "INVALID"}]},
    {"op": "Obvious", "facts": [], "other": [obvious()]},
    {"op": "Intro", **obvious()}, {"operation": []}, {"op": {}},
    {"typo": []}, {"facts": [obvious()]}, {"steps": [obvious()], "extra": 1},
    {"steps": [{"op": "NeverRegistered"}]}, {"typo": [obvious(), {}]},
    '{"operation":"Intro","operation":"Obvious","facts":[]}',
    '{"operation":', {"steps": "GivenLater"},
])
async def test_invalid_body_preserves_siblings_and_input(session, bad):
    model.bind_session_context(session)
    op = split()
    op["proofs"][1]["body"] = bad
    args = edit([{"operation": "Have", "name": "a", "statement": "True"}, op])
    before = copy.deepcopy(args)
    _, failed = await mcp._edit_tool_logic(session, args)
    assert not failed and args == before
    have, branch = session.root.fill.await_args.args[1]
    assert have.raw["name"] == "a"
    nil, cons = branch.raw["proofs"]
    assert nil["body"] == [obvious("fact2")] and cons["body"] == []
    assert len(session.warnings) == 1
    assert "Skipped invalid subtree at proof_operations[1].proofs[1].body" in session.warnings[0]


@pytest.mark.asyncio
async def test_batch_cooldown_and_budget(session, monkeypatch):
    monkeypatch.setattr(mcp.config, "ENABLE_MUTATE_COOLDOWN", True)
    executor = mcp.ToolExecutor(session, count_on_dispatch=True)
    executor._last_mutate_fail_time = 10
    monkeypatch.setattr(mcp, "time", lambda: 10.1)
    args = edit({"steps": [{"op": "Intro"}, obvious()]})
    assert await executor.execute("edit", args) == ("ok", False)
    assert len(session.root.fill.await_args.args[1]) == 2
    assert session.total_tool_calls == 1
    assert (await executor.execute("edit", edit({"steps": [obvious()]})))[1]
    assert session.root.fill.await_count == 1


@pytest.mark.asyncio
async def test_ordinary_extra_data_and_branch_slots(session):
    model.bind_session_context(session)
    leaf = {**obvious(), "metadata": ["not", "a", "proof"]}
    args = edit([{"operation": "Branch", "cases": [
        {"name": "pos", "statement": {"english": "positive", "isabelle": "P"},
         "proof": {"operations": [leaf]}},
        {"name": "neg", "statement": {"english": "negative", "isabelle": "¬ P"},
         "proof": []}]}])
    assert await mcp._edit_tool_logic(session, args) == ("ok", False)
    parsed, = session.root.fill.await_args.args[1]
    pos, neg = parsed.raw["cases"]
    assert pos["proof"] == [leaf] and neg["proof"] == []


def unnamed_have():
    return {"operation": "Have", "thought": "Intermediate fact",
            "statement": {"english": "Truth", "conclusion": "True"}}


def test_strict_null_thought_is_omission(session):
    inner = dict(unnamed_have(), name="inner")
    outer = dict(unnamed_have(), name="outer")
    raw = edit([dict(outer, thought=None, proof=[dict(inner, thought=None)])])
    del outer["thought"], inner["thought"]
    assert mcp.normalize_edit(session, raw) == edit([dict(outer, proof=[inner])])
    assert raw["proof_operations"][0]["thought"] is None


@pytest.mark.asyncio
async def test_missing_have_name_from_maximum_tree(session):
    model.bind_session_context(session)
    # The Codex API response omitted both name and the optional thought and
    # used the short statement form. Only the missing name needs repairing.
    args = edit([{"operation": "Have", "statement": {"english": "Truth", "isabelle": "True"},
                  "proof": [obvious("premise0")]}])
    before = copy.deepcopy(args)
    assert await mcp._edit_tool_logic(session, args) == ("ok", False)
    parsed, = session.root.fill.await_args.args[1]
    assert parsed.raw["name"] == "aoa_have_1"
    assert args == before
    session._log_meta.assert_called_once_with(
        "EDIT_NORMALIZATION", changes=[("proof_operations[0]", "name", "aoa_have_1")])


def test_have_names_avoid_context_and_decoded_batch(session):
    def reserve(facts):
        facts[model.IsaTerm.from_agent("aoa_have_1(1)")] = model.IsaTerm.from_agent("True")
    session.root._fixed_facts_at_me.side_effect = reserve
    have = unnamed_have()
    cases = split()
    cases["proofs"][1]["body"] = json.dumps({"steps": [
        have, dict(have, name="aoa_have_2"), obvious("aoa_have_3")]})
    args = edit([have, cases, have])
    first = mcp.normalize_edit(session, args)
    outer, branch, last = first["proof_operations"]
    inner, named, ref = branch["proofs"][1]["body"]
    assert [o["name"] for o in (outer, inner, named, last)] == [
        "aoa_have_4", "aoa_have_5", "aoa_have_2", "aoa_have_6"]
    assert ref == obvious("aoa_have_3")
    assert "name" not in have
    assert first == mcp.normalize_edit(session, first) == mcp.normalize_edit(session, args)
    assert session.fact_name_counter == 0


@pytest.mark.parametrize("name", ["already_named", "", None, 1])
def test_present_have_name_is_not_repaired(session, name):
    args = edit([dict(unnamed_have(), name=name)])
    assert mcp.normalize_edit(session, args) == args
    session._log_meta.assert_not_called()


@pytest.mark.asyncio
async def test_unnamed_have_does_not_relax_other_fields(session):
    model.bind_session_context(session)
    args = edit([{"operation": "Have"}])
    message, failed = await mcp._edit_tool_logic(session, args)
    assert failed and "statement" in message
    session.root.fill.assert_not_awaited()


def test_named_leaf_results_and_qualified_references(session):
    session.root = Mock(spec=model.Root)
    chain = Mock(spec=model.Chaining, chain_name="aoa_have_1", result_facts=None)
    compute = Mock(spec=model.Compute, result_name="aoa_have_2")
    derive = Mock(spec=model.Derive, result_name="aoa_have_3")
    session.root.sub_nodes = [chain, compute, derive]
    args = edit([unnamed_have(), obvious("local.aoa_have_4(2)")])
    assert mcp.normalize_edit(session, args)["proof_operations"][0]["name"] == "aoa_have_5"


@pytest.mark.asyncio
async def test_corruption_still_rejects_entire_edit(session):
    model.bind_session_context(session)
    case = split()
    case["proofs"][1]["body"] = json.dumps(obvious("\ud800"))
    _, failed = await mcp._edit_tool_logic(session, edit([case]))
    assert failed and not session.warnings
    session.root.fill.assert_not_awaited()


@pytest.mark.asyncio
@pytest.mark.parametrize("op", ["CaseSplit", "Induction"])
async def test_lift_sibling_case_at_nearest_split(session, op):
    model.bind_session_context(session)
    # From RedBlackTree_lbalance, a Node branch was inside Leaf.body[1].
    left = dict(split(), target_isabelle_term="c")
    right = dict(split(), target_isabelle_term="ac")
    misplaced = {"case_name": "Node", "case_variables": ["ac"], "premise_name": "ih", "body": [right]}
    inner = {"operation": op, "target_isabelle_term": "a",
             "proofs": [{"case_name": "Leaf", "body": [left, misplaced]}]}
    if op == "Induction":
        inner["variables"] = [{"name": "a", "status": "fixed"}]
    outer = split()
    outer["proofs"][1]["body"] = [inner]
    args = edit([outer])
    saved = copy.deepcopy(args)
    _, failed = await mcp._edit_tool_logic(session, args)
    assert not failed and not session.warnings and args == saved
    parsed, = session.root.fill.await_args.args[1]
    cases = parsed.raw["proofs"][1]["body"][0]["proofs"]
    assert [(c["case_name"], c["body"][0]["target_isabelle_term"]) for c in cases] == [
        ("Leaf", "c"), ("Node", "ac")]
    assert cases[1]["case_variables"] == ["ac"]
    assert cases[1]["premise_name"] == "ih"


@pytest.mark.asyncio
async def test_conflicting_case_does_not_overwrite_proof(session):
    model.bind_session_context(session)
    case = split()
    case["proofs"][0]["body"] = [{"case_name": "cons", "body": [obvious("wrong")]}]
    _, failed = await mcp._edit_tool_logic(session, edit([case]))
    assert not failed
    parsed, = session.root.fill.await_args.args[1]
    nil, cons = parsed.raw["proofs"]
    assert nil["body"] == [] and cons["body"] == [obvious("fact0", "fact1")]
    assert "missing field operation" in session.warnings[0]


@pytest.mark.asyncio
async def test_subtree_message_uses_live_slot(session):
    model.bind_session_context(session)
    goal = Mock(spec=model.GoalNode, local_step="Cons", supplied_proof_key="Cons",
                id="2.Cons", sub_nodes=[])
    goal.should_I_show_pending_goal.return_value = (Mock(), "2.Cons.1")
    session.root.locate_node.return_value = goal
    node = Mock(spec=model.CaseSplit, sub_nodes=[goal])
    session.root.fill.return_value.committed = [node]
    case = split()
    case["proofs"][1]["body"] = [{}]
    _, failed = await mcp._edit_tool_logic(session, edit([case]))
    assert not failed
    assert session.warnings == [
        "Skipped invalid subtree at proof_operations[0].proofs[1].body[0] (Cons): "
        "missing field operation. Fill step 2.Cons.1."]


@pytest.mark.asyncio
async def test_invalid_operation_does_not_shift_positional_proofs(session):
    model.bind_session_context(session)
    ops = [{"operation": "SplitConjs", "proofs": [
        [{"operation": "Have"}], [obvious("premise1")], [{"operation": "Unknown"}]]}]
    _, failed = await mcp._edit_tool_logic(session, edit(ops))
    assert not failed
    parsed, = session.root.fill.await_args.args[1]
    assert parsed.raw["proofs"] == [[], [obvious("premise1")], []]
    assert len(session.warnings) == 2


@pytest.mark.asyncio
async def test_malformed_replacement_does_not_change_amend_semantics(session):
    model.bind_session_context(session)
    args = dict(edit([{"operation": "Have"}, obvious()]), action="amend")
    _, failed = await mcp._edit_tool_logic(session, args)
    assert failed
    session.root.amend.assert_not_called()


@pytest.mark.parametrize("cls", [model.Induction, model.CaseSplit])
@pytest.mark.parametrize("actual,supplied,expected", [
    (["Nil", "Cons"], ["nil", "CONS"], {"Nil": "nil", "Cons": "CONS"}),
    (["Suc1"], ["suc"], {"Suc1": "suc"}),
    (["Suc1", "Suc2"], ["Suc"], {}),
    (["Node1", "Node"], ["Node"], {"Node": "Node"}),
    (["Nil"], ["nil", "NIL"], {}),
    (["Cons"], ["Cons", "cons"], {"Cons": "Cons"}),
    (["0"], ["1"], {}),
    (["Nil"], ["old-Nil"], {}),
    (["NIL", "Nil", "Nil1"], ["nil"], {}),
])
def test_case_match_priority_and_ambiguity(cls, actual, supplied, expected):
    node = cls.__new__(cls)
    node._supplied_proofs = {k: (None, []) for k in supplied}
    assert node._proof_keys(actual) == expected


@pytest.mark.parametrize("bad", [
    {"case_name": "Cons"}, {"case_name": "Cons", "body": None},
    {"case_name": "Cons", "body": [], "case_variables": [{}]},
    {"case_name": "Nil", "body": []}, {"body": []}, 1,
])
@pytest.mark.asyncio
async def test_invalid_case_descriptor_keeps_siblings(session, bad):
    model.bind_session_context(session)
    case = split()
    case["proofs"][1] = bad
    _, failed = await mcp._edit_tool_logic(session, edit([case]))
    assert not failed
    parsed, = session.root.fill.await_args.args[1]
    assert parsed.raw["proofs"][0] == {"case_name": "Nil", "body": [obvious("fact2")]}
    assert len(session.warnings) == 1
    assert "proof_operations[0].proofs[1]" in session.warnings[0]


@pytest.mark.asyncio
async def test_wrapped_sequence_recovery(session):
    model.bind_session_context(session)
    case = split()
    case["proofs"][1]["body"] = {"steps": [{}, obvious("a"), obvious("b")]}
    _, failed = await mcp._edit_tool_logic(session, edit([case]))
    assert not failed
    parsed, = session.root.fill.await_args.args[1]
    assert parsed.raw["proofs"][1]["body"] == [obvious("a")]
    assert len(session.warnings) == 2


@pytest.mark.asyncio
async def test_invalid_amend_cannot_clear_case(session):
    model.bind_session_context(session)
    case = split()
    case["proofs"][1]["body"] = [{}]
    _, failed = await mcp._edit_tool_logic(session, dict(edit([case]), action="amend"))
    assert failed
    session.root.amend.assert_not_called()
