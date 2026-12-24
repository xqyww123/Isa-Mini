"""AoA_enable_locale (CONCEPT_A_MINILANG_PLAN 3.1): a call with it off neither
accepts Interpret_Locale nor advertises it; everything else stays."""
import json

from jsonschema import Draft202012Validator

from IsaMini.AoA import mcp_http_server as mcp, model


def _call(enable_locale):
    runtime = model.Runtime()
    runtime.enable_locale = enable_locale
    return runtime, mcp._edit_schema_for(runtime)


def test_on_by_default():
    assert model.Runtime().enable_locale
    runtime, schema = _call(True)
    assert "Interpret_Locale" in runtime.operations
    assert {"$ref": "#/$defs/Interpret_Locale"} in schema["$defs"]["Operation"]["anyOf"]


def test_off_removes_only_interpret_locale():
    runtime, schema = _call(False)
    on_runtime, on_schema = _call(True)
    assert set(on_runtime.operations) - set(runtime.operations) == {"Interpret_Locale"}
    assert set(on_schema["$defs"]) - set(schema["$defs"]) == {"Interpret_Locale"}
    assert "Interpret_Locale" not in json.dumps(schema)
    Draft202012Validator.check_schema(schema)
    assert "Interpret_Locale" in mcp.BASE_EDIT_SCHEMA["$defs"]
