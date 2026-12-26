"""Proof schema options are local to a proof and independent of driver mode."""
import copy
import json
import pytest
from jsonschema import Draft202012Validator
from IsaMini.AoA import mcp_http_server as mcp, model
from IsaMini.AoA.driver_openai_api import _flatten_edit_schema_deepseek, _strictify_schema
from IsaMini.AoA.test_edit_input import edit
from IsaMini.AoA.test_mcp_transport import main_session


def tools(thought, english):
    session = main_session()
    session._can_offer_dispatch_tools = lambda: True
    session.runtime.gen_thought = thought
    session.runtime.gen_english = english
    return mcp._tool_schemas_for(session)


@pytest.mark.parametrize("thought", [False, True])
@pytest.mark.parametrize("english", [False, True])
def test_generation_options(thought, english):
    orig = copy.deepcopy(mcp.BASE_EDIT_SCHEMA)
    schema = tools(thought, english)
    raw = schema["edit"]["schema"]
    defs = raw["$defs"]
    assert ("Thought" in defs) == thought
    assert defs["FactByDescription"] == orig["$defs"]["FactByDescription"]
    assert defs["FactByDescription"]["required"] == ["english"]
    for name in model.Runtime().operations:
        op = defs[name]
        assert ("thought" in op["properties"]) == (thought and name not in {"Obvious", "Contradiction"})
        assert "thought" not in op["required"]
    for long in (defs["LongStatement"], schema["request"]["schema"]["properties"][
            "general_lemmas"]["items"]["properties"]["statement"]):
        assert ("english" in long["properties"]) == english
        assert long["required"] == (["english", "conclusion"] if english else ["conclusion"])
        assert {"for_any", "premises"} <= long["properties"].keys()
    short = defs["ShortStatement"]
    if english:
        assert short == orig["$defs"]["ShortStatement"]
    else:
        assert short == dict(type="string", description="Isabelle/HOL proposition with literal numbers type-annotated")
    statement = {"conclusion": "True"}
    if english:
        statement["english"] = "Truth"
    binding = dict(name="h", statement=statement if english else "True")
    proof = [dict(operation="Obtain", variables=[dict(name="x", type="nat")], constraints=[binding]),
             dict(operation="Branch", cases=[binding, dict(binding, name="k")])]
    args = edit([dict(operation="Have", name="lemma", statement=statement, proof=proof)])
    validator = Draft202012Validator(raw)
    validator.validate(args)
    validator.validate({"edits": [args]})
    flat = mcp._flatten_edit_schema(raw)
    for derived in (flat, mcp._merge_edit_operations_schema(flat), _strictify_schema(flat),
                    _flatten_edit_schema_deepseek(raw)):
        assert ('"thought"' in json.dumps(derived)) == thought
        mcp._assert_no_refs(derived)
    assert orig == mcp.BASE_EDIT_SCHEMA
    assert tools(True, True)["request"]["schema"] == mcp._cc_request_lemmas_schema
    assert "english" in mcp._cc_request_lemmas_schema["properties"][
        "general_lemmas"]["items"]["properties"]["statement"]["required"]


def test_default_off_and_legacy_mcp_input():
    s = main_session()
    assert not s.runtime.gen_english and not s.runtime.gen_thought
    rule = dict(english="split on list constructors")
    case = dict(operation="CaseSplit", target_isabelle_term="xs", rule=rule, thought="Split")
    args = edit([dict(operation="Have", name="h", statement=dict(english="Truth", conclusion="True"),
                      proof=[case])])
    normalized = mcp.normalize_edit(s, args, for_mcp=True)
    have, = normalized["proof_operations"]
    assert have["statement"] == {"conclusion": "True"}
    assert have["proof"][0]["rule"] == rule
    assert "thought" not in have["proof"][0]
    assert args["proof_operations"][0]["statement"]["english"] == "Truth"
    Draft202012Validator(mcp._edit_schema_for(s.runtime)).validate(normalized)


def test_statement_validation_with_no_gloss():
    assert model.validate(model.LongStatement, {"conclusion": "P"}, "s") == {"english": "", "conclusion": "P"}
    assert model.validate(model.ShortStatement, "P", "s") == {"english": "", "conclusion": "P"}
    assert model.validate(model.SuggestedLemma, dict(name="l", statement={"conclusion": "P"}), "l")[
        "statement"]["conclusion"] == "P"
    with pytest.raises(model.ArgumentError):
        model.validate(model.LongStatement, {"english": "Truth"}, "s")
