"""Repair edit arguments before schema or tree validation."""
from __future__ import annotations

import copy
import json
from dataclasses import dataclass
from typing import Any

from jsonschema import Draft202012Validator

from . import model

from .edit_schema import BASE_EDIT_SCHEMA
from .model import (ArgumentError, ArgumentError_UnknownProofOperation, Chaining,
                    Compute, Derive, Hyps, Node, NonLeaf_Node, Session)

_DEFS = BASE_EDIT_SCHEMA["$defs"]
# A sole field such as "facts" or a case name is not a redundant envelope.
_RESERVED = {key for schema in _DEFS.values() for key in schema.get("properties", {})}
_CASE_FIELDS = _DEFS["CaseProofs"]["items"]["properties"].keys()
_RESERVED.update(_CASE_FIELDS, {"op", "target_step", "action"})
_WRAPPERS = {"steps", "operations", "proof_operations"}


def _unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError
    return obj


def _invalid_constant(value):
    raise ValueError


class _CorruptInput(ArgumentError):
    pass


def _array(value: Any, path: str, changes: list, operations: dict) -> Any:
    """Unwrap a Proof, never the array of cases or positional subgoals."""
    if isinstance(value, str) and value.lstrip().startswith(("[", "{")):
        try:
            decoded = json.loads(value, object_pairs_hook=_unique_object,
                                 parse_constant=_invalid_constant)
        except (ValueError, RecursionError):
            return value  # the normal array validator will reject this
        if _find_lone_surrogate(decoded):
            raise _CorruptInput({}, "Input validation error: argument text contains an "
                                    "unpaired UTF-16 surrogate.")
        changes.append((path, "json"))
        value = decoded
    if isinstance(value, dict) and len(value) == 1:
        field, inner = next(iter(value.items()))
        if (field in _WRAPPERS or (field.isidentifier() and field not in _RESERVED
                                   and field not in operations)):
            items = inner if isinstance(inner, list) else [inner]
            if (field in _WRAPPERS and isinstance(inner, list) and items) or (
                    items and all(isinstance(item, dict) and
                                  isinstance(item.get("operation", item.get("op")), str)
                                  for item in items)):
                changes.append((path, "unwrap", field))
                value = inner
    if isinstance(value, dict):
        changes.append((path, "singleton"))
        return [value]
    return value


def is_batch(ops: Any, session: Session) -> bool:
    if isinstance(ops, (dict, str)):
        try:
            ops = _array(ops, "proof_operations", [], session.operations)
        except (ArgumentError, RecursionError):
            return False
    return isinstance(ops, list) and len(ops) > 1


def _reserved_fact_names(session: Session, ops: Any) -> set[str]:
    """Include existing facts and explicit names anywhere in the decoded batch."""
    names: set[str] = set()

    def reserve(value: Any) -> None:
        if isinstance(value, dict):
            for field in value.values():
                reserve(field)
        elif isinstance(value, list):
            for element in value:
                reserve(element)
        elif isinstance(value, str):
            name = value.removeprefix("local.").partition("(")[0]
            if name.startswith("aoa_have_"):
                names.add(name)

    reserve(ops)
    facts: Hyps = {}
    stack: list[Node] = [session.root]
    while stack:
        node = stack.pop()
        node._fixed_facts_at_me(facts)
        node._fixed_facts_after_me(facts)
        # Some named results are not exposed as fixed facts in the tree.
        if isinstance(node, Chaining):
            reserve(node.chain_name)
            facts.update(node.result_facts or [])
        elif isinstance(node, (Compute, Derive)):
            reserve(node.result_name)
        if isinstance(node, NonLeaf_Node):
            stack.extend(node.sub_nodes)
    for fact in facts:
        reserve(fact.unicode)
    return names


def _lift_cases(entries: list, path: str, changes: list, origins: dict[int, str]) -> None:
    """Recover a sibling case placed inside a case body. Never search across
    splits or lift a duplicate, a real operation, or arbitrary case metadata."""
    def is_case(obj):
        return (isinstance(obj, dict) and isinstance(obj.get("case_name"), str)
                and isinstance(obj.get("body"), list)
                and obj.keys() <= _CASE_FIELDS)

    candidates = [(i, j, child) for i, case in enumerate(entries) if is_case(case)
                  for j, child in enumerate(case["body"]) if is_case(child)]
    if not candidates:
        return
    names = [case["case_name"].casefold() for case in entries
             if isinstance(case, dict) and isinstance(case.get("case_name"), str)]
    names.extend(c["case_name"].casefold() for _, _, c in candidates)
    lifted = []
    for i, j, child in reversed(candidates):
        if names.count(child["case_name"].casefold()) == 1:
            origins[id(child)] = f"{path}[{i}].body[{j}]"
            lifted.append(entries[i]["body"].pop(j))
            changes.append((f"{path}[{i}].body[{j}]", "lift_case", child["case_name"]))
    entries.extend(reversed(lifted))


@dataclass(frozen=True)
class SkippedSubtree:
    path: str
    reason: str
    case: str | None
    # Committed operation indices and runtime subgoal keys. Only the tail
    # of a sequence can leave a fillable slot after the edit.
    route: tuple[int | str, ...] | None

    def message(self, outcome: model.EditOutcome, session: Session, *, path_prefix: str = "") -> str:
        label = f" ({self.case})" if self.case else ""
        msg = f"Skipped invalid subtree at {path_prefix}{self.path}{label}: {self.reason.rstrip('.')}."
        if not self.route:
            return msg
        children = outcome.committed
        node = None
        for key in self.route:
            if isinstance(key, int):
                explicit = [n for n in children if not (
                    isinstance(n, model.Intro) and n._auto_injected)]
                if key >= len(explicit):
                    return msg
                node = explicit[key]
            else:
                matches = [n for n in children if isinstance(n, model.GoalNode)
                           and (n.supplied_proof_key == key or
                                (isinstance(node, model.Branch) and n.local_step == key))]
                if len(matches) != 1:
                    return msg
                node = matches[0]
            if not isinstance(node, NonLeaf_Node):
                return msg
            children = node.sub_nodes
        if isinstance(node, model.StdBlock):
            try:
                if session.root.locate_node(node.id) is not node or not node.opening():
                    return msg
                if pending := node.should_I_show_pending_goal():
                    return f"{msg} Fill step {session._display_id(pending[1])}."
            except model.NodeNotFound:
                pass
        return msg


def normalize_edit(session: Session, args: dict, *, flat: bool = False, for_mcp: bool = False,
                   skipped: list[SkippedSubtree] | None = None,
                   reserved: set[str] | None = None,
                   sdk_schema: dict | None = None) -> dict:
    """Keep the input intact. Only visit positions declared to hold proofs.

    The MCP SDK checks its advertised schema before dispatch. A flattened
    client has a single Obvious object in place of a nested Proof array.
    """
    if "proof_operations" not in args or args.get("action") == "delete":
        return args
    # Codex explicitly permits a serialized proof_operations array. Its
    # contents can be more expressive than the flattened object schema.
    # The shared handler will decode this string after SDK validation.
    if flat and isinstance(args["proof_operations"], str):
        return args
    operations = session.operations
    changes: list[tuple[str, ...]] = []
    unnamed: list[tuple[dict, str]] = []
    origins: dict[int, str] = {}

    def operation(item, here, route):
        if not isinstance(item, dict):
            return item
        name = item.get("operation", item.get("op"))
        if not isinstance(name, str):
            if "operation" in item or "op" in item:
                raise ArgumentError_UnknownProofOperation({"operation": name}, operations)
            return item
        meta = operations.get(name)
        if meta is None:
            raise ArgumentError_UnknownProofOperation({"operation": name}, operations)
        schema = _DEFS.get(name) or meta.cls.construct_schema
        props = schema["properties"]
        # Strict providers encode an omitted optional thought as JSON null.
        if ("thought" in props and "thought" not in schema.get("required", [])
                and item.get("thought") is None):
            item.pop("thought", None)
        # Ordinary TypedDict validation ignores extras. Never discard a
        # competing body when recovering the operation discriminator.
        if "op" in item and "op" not in props:
            extra = item.keys() - props.keys() - meta.toolarg_typed_dict.__annotations__.keys()
            if unexpected := extra - {"op", "thought"}:
                raise ArgumentError(item, f"{here}: additionalProperties {sorted(unexpected)!r}")
            if "operation" in item and item["op"] != name:
                raise ArgumentError(item, f"{here}: operation != op")
            item["operation"] = item.pop("op")
            changes.append((here, "op"))
        # Older calls requested auto-pick explicitly. Strict clients use null.
        if (name in ("CaseSplit", "Induction")
                and "rule" in item and item["rule"] in ("default", None)):
            del item["rule"]
        # Older MCP clients may still send explanatory text. Adapt only
        # proof fields, never rule.english or other retrieval inputs.
        if for_mcp:
            if not session.runtime.gen_thought and "thought" in props:
                item.pop("thought", None)
            if (not session.runtime.gen_english and isinstance(item.get("statement"), dict)
                    and props.get("statement", {}).get("$ref") == "#/$defs/LongStatement"):
                item["statement"].pop("english", None)
        if name == "Have" and "name" not in item:
            item = item.copy()
            unnamed.append((item, here))
            item["name"] = ""  # allocated after collecting all explicit names
        for key in ("proof", "proofs", "cases", "exhaustiveness_proof", "constraints"):
            if key not in item or key not in props:
                continue
            field = props[key]
            if key == "exhaustiveness_proof" and name == "Branch":
                # Flat tools spell the explicit empty proof as GivenLater.
                if not flat and item[key] == "GivenLater":
                    item[key] = []
                item[key] = proof(item[key], f"{here}.{key}", (*route, "0"))
                continue
            if field.get("$ref") == "#/$defs/CaseProofs":
                # Older callers used this sentinel before inline cases were supported.
                if item[key] in ("GivenLater", None):
                    del item[key]
                    continue
                field = _DEFS["CaseProofs"]
                if isinstance(item[key], list):
                    item[key] = named_cases(item[key], field["items"], f"{here}.{key}", route)
                    continue
            elif key == "proofs" and name in ("InferenceRule", "Tactic"):
                field = _DEFS["SplitConjs"]["properties"]["proofs"]
            item[key] = visit(item[key], field, f"{here}.{key}", route)
        return item

    def check(item, here, nested):
        # Recovery only. Never validate a proof by constructing live nodes.
        if sdk_schema is None:
            model.Parse_Nodes(model.Cons(model._RawOp(copy.deepcopy(item), here), None))
            return
        if not isinstance(item, dict):
            raise ArgumentError({}, f"{here}: expected a proof operation object, got {type(item).__name__}")
        if "operation" not in item:
            raise model.ArgumentError_MissingRequiredKeys({}, here, ["operation"])
        if flat:
            schema = sdk_schema["properties"]["proof_operations"]["items"]
            if nested:
                members = schema.get("anyOf") or schema.get("oneOf") or [schema]
                schema = next(m["properties"]["proof"] for m in members
                              if "proof" in m.get("properties", {}))
        else:
            schema = sdk_schema["$defs"].get(item["operation"])
            if schema is None:
                raise ArgumentError_UnknownProofOperation(item, operations)
        validator = Draft202012Validator({**schema, "$defs": sdk_schema.get("$defs", _DEFS)})
        error = next(validator.iter_errors(item), None)
        if error is not None:
            raise ArgumentError(item, error.message)

    def named_cases(entries, schema, path, route):
        _lift_cases(entries, path, changes, origins)
        result = []
        seen: set[str] = set()
        inherit = not flat and args.get("action") == "amend" and any(
            isinstance(e, dict) and e.get("body") == "GivenLater" for e in entries)
        for i, entry in enumerate(entries):
            here = origins.get(id(entry), f"{path}[{i}]")
            if isinstance(entry, dict):
                if entry.get("case_variables") is None:
                    entry.pop("case_variables", None)
                binding = entry.get("premise_name")
                if binding is None or (isinstance(binding, str) and not binding.strip()):
                    entry.pop("premise_name", None)
            label = entry.get("case_name") if isinstance(entry, dict) else None
            if not isinstance(label, str):
                label = None
            if skipped is not None or inherit:
                # Validate the descriptor separately from its recursive body.
                # Never infer case variables or overwrite an earlier branch.
                header = dict(entry, body=[]) if isinstance(entry, dict) and "body" in entry else entry
                error = next(Draft202012Validator({**schema, "$defs": _DEFS})
                             .iter_errors(header), None)
                reason = None
                if error:
                    reason = error.message
                elif label in seen:
                    reason = "duplicate case_name"
                elif label == model.CASE_EXISTING or label.startswith((model.PREFIX_OLD, model.PREFIX_NEW)):
                    reason = "reserved case_name"
                if reason:
                    if skipped is None:
                        raise ArgumentError(entry, f"{here}: {reason}")
                    skipped.append(SkippedSubtree(here, reason, label, None))
                    continue
                seen.add(label)
            if isinstance(entry, dict) and label is not None and "body" in entry:
                body = entry["body"]
                if not flat and body == "GivenLater":
                    # Keep binding-only updates. The case matcher inherits
                    # the previous proof when a binding has no body.
                    if inherit and not ("case_variables" in entry or "premise_name" in entry):
                        continue
                    entry["body"] = []
                elif body is None and skipped is not None:
                    skipped.append(SkippedSubtree(here + ".body", "expected an array, got null",
                                                  label, (*route, label)))
                    entry["body"] = "GivenLater" if flat else []
                else:
                    entry["body"] = proof(body, here + ".body", (*route, label), label)
            result.append(entry)
        return result

    def proof(value, path, route=(), case=None, *, nested=True):
        if value is None or value == "GivenLater":
            return value
        start = len(changes)
        items = _array(value, path, changes, operations)
        if not isinstance(items, list):
            if nested and skipped is not None:
                skipped.append(SkippedSubtree(path, f"expected an array, got {type(items).__name__}",
                                              case, route))
                return "GivenLater" if flat else []
            return items
        kept = []
        for i, item in enumerate(items):
            here = f"{path}[{i}]"
            if skipped is not None and kept and kept[-1]["operation"] == "Obvious":
                skipped.append(SkippedSubtree(here, "no operation may follow Obvious", case, None))
                continue
            mark = len(skipped) if skipped is not None else 0
            try:
                item = operation(item, here, (*route, len(kept)))
                if skipped is not None:
                    check(item, here, nested)
            except ArgumentError as exc:
                if (skipped is None or isinstance(exc, _CorruptInput)
                        or (not nested and len(items) == 1)):
                    raise
                del skipped[mark:]
                reason = exc.reason
                if isinstance(exc, model.ArgumentError_MissingRequiredKeys):
                    reason = "missing " + exc.requirement.replace("`", "")
                elif reason.startswith(here + ": "):
                    reason = reason[len(here)+2:]
                skipped.append(SkippedSubtree(here, reason, case,
                                              route if i == len(items) - 1 else None))
                if not nested and i == len(items) - 1 and not kept:
                    raise
            else:
                kept.append(item)
        if flat and nested:
            if not kept:
                return "GivenLater"
            if len(kept) == 1:
                if isinstance(value, dict) and changes[start:] == [(path, "singleton")]:
                    del changes[start:]
                return kept[0]
        return kept

    def visit(value, schema, path, route, case=None):
        if schema.get("$ref") == "#/$defs/Proof":
            return proof(value, path, route, case)
        if schema.get("$ref") == "#/$defs/ShortStatement" and isinstance(value, dict):
            if "isabelle" in value:
                value = model.normalize_short_statement_key(value, path)
                changes.append((path, "isabelle", "conclusion"))
            if for_mcp and not session.runtime.gen_english:
                # Let the SDK reject unrelated fields instead of losing them.
                if value.keys() <= model.LongStatement.__annotations__.keys():
                    return model.validate(model.ShortStatement, value, path)["conclusion"]
            return value
        if isinstance(value, list) and "items" in schema:
            out = []
            for i, v in enumerate(value):
                label = v.get("case_name") if isinstance(v, dict) else None
                key = label if isinstance(label, str) else str(i + 1)
                out.append(visit(v, schema["items"], f"{path}[{i}]", (*route, key), label))
            return out
        if isinstance(value, dict):
            for key, sub in schema.get("properties", {}).items():
                if key in value:
                    value[key] = visit(value[key], sub, f"{path}.{key}", route, case)
        return value

    try:
        ops = proof(copy.deepcopy(args["proof_operations"]), "proof_operations", nested=False)
        if unnamed or reserved is not None:
            # A repeated invalid edit must keep its loop-detection signature.
            # Allocate only after decoding all nested proofs, without advancing
            # the shared Chaining counter or modifying the advertised schema.
            if reserved is None:
                reserved = set()
            reserved.update(_reserved_fact_names(session, ops))
            index = 1
            for item, here in unnamed:
                while f"aoa_have_{index}" in reserved:
                    index += 1
                item["name"] = f"aoa_have_{index}"
                reserved.add(item["name"])
                changes.append((here, "name", item["name"]))
                index += 1
    except RecursionError as error:
        raise ArgumentError({}, str(error)) from None
    if changes:
        session._log_meta("EDIT_NORMALIZATION", changes=changes)
    return {**args, "proof_operations": ops}


def _find_lone_surrogate(obj, path: str = "") -> tuple[str, str] | None:
    """(JSON path, string) of the first string containing a lone UTF-16
    surrogate (code point in U+D800–U+DFFF), or None. Any code point in that
    range in a Python str cannot be UTF-8-encoded, so its presence is an
    exact corruption criterion. (Within ONE document json.loads merges a valid
    escape pair into one non-BMP character — but a streaming decode that
    parses each delta separately can split the pair, which is how lone
    surrogates actually arise.) Dict KEYS are scanned too, not just values."""
    if isinstance(obj, str):
        if any(0xD800 <= ord(c) <= 0xDFFF for c in obj):
            return (path or "$", obj)
        return None
    if isinstance(obj, dict):
        for k, v in obj.items():
            hit = (_find_lone_surrogate(k, f"{path}.{k}(key)")
                   or _find_lone_surrogate(v, f"{path}.{k}"))
            if hit:
                return hit
        return None
    if isinstance(obj, list):
        for i, v in enumerate(obj):
            hit = _find_lone_surrogate(v, f"{path}[{i}]")
            if hit:
                return hit
        return None
    return None
