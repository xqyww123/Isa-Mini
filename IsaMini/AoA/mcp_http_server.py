"""
Singleton multi-session MCP HTTP server for proof tools.

Architecture:
- One HTTP server, one port, multiple proof sessions on different URL paths
- Each session (including forks) gets its own endpoint: /mcp/<session_id>
- Each endpoint has its own MCP server, claude-agent-sdk's tool server
  (`create_sdk_mcp_server`) over the hand-written schemas
- Tool handlers close over their Session instance and call bind_session_context
  per-request (uvicorn gives each request an empty contextvars.Context, so both
  _session_var and the ambient Connection must be re-established here)
- The Agent SDK connects via the HTTP URL (the `mcp_servers` option)

Usage:
    server = await ProofMCPHTTPServer.get_or_create()
    url = await server.register_session("my_session_id", session)
    await server.unregister_session("my_session_id")
"""

from __future__ import annotations

import asyncio
import contextlib
from contextvars import ContextVar
from dataclasses import dataclass, field
import copy
import json
import os
import sys
import socket
from inspect import cleandoc
from time import time
from typing import Any

from io import StringIO

import uvicorn
from claude_agent_sdk import SdkMcpTool, create_sdk_mcp_server
from mcp.server.lowlevel import Server as MCPServer
from mcp.server.streamable_http_manager import StreamableHTTPSessionManager
from mcp.types import CallToolResult, TextContent, ToolAnnotations

from Isabelle_RPC_Host import pretty_unicode
from Isabelle_RPC_Host.universal_key import EntityKind
from .model import (
    Runtime, ToolAudit, BUILTIN_OPERATIONS, _refs_of,
    bind_session_context, Session, Node, NonLeaf_Node, StdBlock,
    Root, GlobalEnv, GoalNode,
    Resolved_Slot, Resolved_Node, EditOutcome,
    IsaTerm, ContinuingInteraction, ImmediateAnswer,
    AoA_Error, ArgumentError, IsabelleError, InternalError, InternalError_UnparsedTerm,
    CannotDelete_Root, NodeNotFound, ProofTreeTooDeep,
    EvaluationStatus, WorkerHandle, WorkerYield, Have, EditVerdict, _is_strict_ancestor,
    _is_direct_global_decl, _enclosing_global_decl,
    Parse_Op_List, Interaction_BadAnswer, SessionQuit, Role_Interaction,
    AnswerIndexes, AnswerIndex, AnswerIndexesOrName, AnswerIndexesOrSpec,
    AnswerInstantiate, AnswerRefutation, AnswerStruggleAssessment,
    AnswerMissingLemmas, AnswerConstraintRequest,
    TOOL_EDIT, TOOL_DELETE, TOOL_SEARCH, TOOL_READ, TOOL_RECALL_REMOVED,
    TOOL_REQUEST_LEMMAS, TOOL_REPORT, TOOL_SUBAGENT, TOOL_CLOSE_SUBAGENT,
    DeletedEntry,
    TOOL_ANSWER_INDEXES, TOOL_ANSWER_INDEX, TOOL_ANSWER_INDEXES_OR_NAME,
    TOOL_ANSWER_INDEXES_OR_SPEC, TOOL_ANSWER_INSTANTIATE,
    TOOL_ANSWER_REFUTATION, TOOL_ANSWER_STRUGGLE_ASSESSMENT,
    TOOL_ANSWER_CONSTRAINT_REQUEST,
    Interaction_StruggleCheckpoint, Interaction_DifficultyEvaluation,
    Interaction_ConfirmLargeDelete,
    LARGE_DELETE_PROVED_THRESHOLD, LARGE_DELETE_TOTAL_THRESHOLD,
    InteractionPrompt, InteractionError, EditResult, InteractionChannel,
    executor_msg,
    ANSWER_TOOLS,
    ALL_PROOF_TOOLS,
    LOOP_REPEAT_THRESHOLD,
    Role_Worker,
    Surrender, Refute, Refresh,
    LMUnreachable, ResourceExhausted, ResourceUnavailable, TechnicalFailure,
    TOOL_REFRESH, TOOL_WRITE_MEMORY,
    print_indent, print_goal, MyIO,
)
import yaml as _yaml
from .retrieval import (
    BATCHED_SEMANTIC_SEARCH,
    _query_tool_logic,
    _cc_query_schema,
    _cc_query_schema_no_experience,
    _with_enum_value,
    _indent_continuation,
    PROOF_TACTIC_LABEL,
)
from . import prompts as P
from . import config


# ============================================================================
# Schema Loading
# ============================================================================

from .edit_input import (SkippedSubtree, _find_lone_surrogate,
                         is_batch as _is_edit_batch, normalize_edit)
from jsonschema import Draft202012Validator
from .edit_schema import BASE_EDIT_SCHEMA, load_schema as _load_schema

_cc_delete_schema = _load_schema("cc_delete.jsonc")
_cc_read_schema = _load_schema("cc_recall.jsonc")
_cc_request_lemmas_schema = _load_schema(
    "cc_request_no_general.jsonc"
    if config.DISABLE_REQUEST_GENERAL_LEMMAS
    else "cc_request.jsonc")
_cc_report_schema = _load_schema("cc_report.jsonc")
_cc_answer_indexes_schema = _load_schema("cc_answer_indexes.jsonc")
_cc_answer_index_schema = _load_schema("cc_answer_index.jsonc")
_cc_answer_indexes_or_name_schema = _load_schema("cc_answer_indexes_or_name.jsonc")
_cc_answer_indexes_or_spec_schema = _load_schema("cc_answer_indexes_or_spec.jsonc")
_cc_answer_instantiate_schema = _load_schema("cc_answer_instantiate.jsonc")
_cc_answer_refutation_schema = _load_schema("cc_answer_refutation.jsonc")
_cc_answer_struggle_assessment_schema = _load_schema("cc_answer_struggle_assessment.jsonc")
_cc_answer_missing_lemmas_schema = _load_schema("cc_answer_missing_lemmas.jsonc")
_cc_answer_constraint_request_schema = _load_schema("cc_answer_constraint_request.jsonc")
_cc_subagent_schema = _load_schema("cc_subagent.jsonc")
_cc_close_subagent_schema = _load_schema("cc_cancel_subagent.jsonc")
_cc_recall_removed_schema = _load_schema("cc_recall_removed.jsonc")
_cc_refresh_schema = _load_schema("cc_refresh.jsonc")
_cc_write_memory_schema = _load_schema("cc_write_memory.jsonc")



def _flatten_edit_schema(schema: dict) -> dict:
    """Produce a Gemini-compatible edit schema: no $defs/$ref, no recursion.

    Proof fields become ``anyOf: [{"const": "GivenLater"}, Obvious]``.
    FactByName.discharge items become ``anyOf: [string, null]``.
    """
    flat = copy.deepcopy(schema)
    defs: dict[str, Any] = flat.pop("$defs", {})

    for d in defs.values():
        if isinstance(d, dict):
            d.pop("additionalProperties", None)

    flat_fact_by_name: dict | None = None

    def _make_flat_fact_by_name() -> dict:
        nonlocal flat_fact_by_name
        if flat_fact_by_name is not None:
            return copy.deepcopy(flat_fact_by_name)
        fbn = copy.deepcopy(defs["FactByName"])
        fbn.pop("additionalProperties", None)
        props = fbn.get("properties", {})
        if "instantiations" in props:
            props["instantiations"]["items"] = _resolve(
                props["instantiations"]["items"])
        if "discharge" in props:
            props["discharge"]["items"] = {
                "anyOf": [{"type": "string"}, {"type": "null"}]
            }
        flat_fact_by_name = fbn
        return copy.deepcopy(fbn)

    def _make_flat_obvious() -> dict:
        obv = copy.deepcopy(defs["Obvious"])
        obv.pop("additionalProperties", None)
        facts_items = obv.get("properties", {}).get("facts", {}).get("items")
        if facts_items and "anyOf" in facts_items:
            facts_items["anyOf"] = [
                _resolve(alt) for alt in facts_items["anyOf"]
            ]
        return obv

    def _make_flat_proof() -> dict:
        return {"anyOf": [{"const": "GivenLater"}, _make_flat_obvious()]}

    def _resolve_operation() -> dict:
        """Inline the full Operation anyOf (all operation types)."""
        op_def = defs["Operation"]
        return _resolve(copy.deepcopy(op_def), in_proof=False)

    def _resolve(node: Any, in_proof: bool = False) -> Any:
        if isinstance(node, dict):
            ref = node.get("$ref")
            if ref and isinstance(ref, str) and ref.startswith("#/$defs/"):
                name = ref[len("#/$defs/"):]
                if name == "Proof":
                    proof = _make_flat_proof()
                    if "description" in node:
                        proof["description"] = node["description"]
                    return proof
                if name == "Operation":
                    if in_proof:
                        return _make_flat_proof()
                    return _resolve_operation()
                if name == "GivenLater":
                    return copy.deepcopy(defs["GivenLater"])
                if name == "FactByName":
                    return _make_flat_fact_by_name()
                if name in defs:
                    resolved = copy.deepcopy(defs[name])
                    if isinstance(resolved, dict):
                        resolved.pop("additionalProperties", None)
                    return _resolve(resolved, in_proof)
                return node
            return {k: _resolve(v, in_proof) for k, v in node.items()}
        if isinstance(node, list):
            return [_resolve(item, in_proof) for item in node]
        return node

    flat = _resolve(flat, in_proof=False)
    flat.pop("additionalProperties", None)

    po = flat.get("properties", {}).get("proof_operations")
    if po and po.get("type") == "array":
        po["type"] = ["array", "string"]
        if "edits" in flat["properties"]:
            flat["properties"]["edits"]["items"]["properties"]["proof_operations"] = copy.deepcopy(po)

    _assert_no_refs(flat)
    return flat


def _assert_no_refs(schema: dict) -> None:
    """A flat schema must contain no $ref or $defs; each flattening checks its
    output with it (`_flatten_edit_schema` here, `_flatten_edit_schema_deepseek`
    in driver_openai_api)."""
    def _check(node: Any, path: str = "") -> None:
        if isinstance(node, dict):
            if "$ref" in node:
                raise AssertionError(f"$ref found at {path}: {node['$ref']}")
            if "$defs" in node:
                raise AssertionError(f"$defs found at {path}")
            for k, v in node.items():
                _check(v, f"{path}.{k}")
        elif isinstance(node, list):
            for i, v in enumerate(node):
                _check(v, f"{path}[{i}]")
    _check(schema)


def _merge_edit_operations_schema(flat: dict) -> dict:
    """Codex variant of the ``edit`` schema: collapse the ``proof_operations``
    item UNION into a SINGLE permissive object.

    codex-cli 0.141.0's MCP->model schema sanitizer empties every ``anyOf``/
    ``oneOf`` branch (and every ``$ref``) to ``{}`` (wire-verified), so a
    discriminated union reaches the model as ``items: {anyOf: [{}, ...]}`` — the
    ``operation`` discriminator and all field names lost, leaving the model to
    guess. Merging the operation members into one object — ``operation`` as an
    enum of the member consts, plus the union of all member properties (first wins
    on key collision), ``required: ["operation"]`` — survives the sanitizer: the
    model receives the discriminator enum and every field name. codex still
    empties nested object/array property *values* to ``{}``, so structured
    sub-fields keep only their name (their shape must be conveyed in the tool
    description); the model's emitted ops are unchanged and still validated
    against the real schema server-side."""
    import copy
    flat = copy.deepcopy(flat)
    items = flat["properties"]["proof_operations"]["items"]
    members = items.get("anyOf") or items.get("oneOf") or [items]
    op_consts: list = []
    merged_props: dict = {}
    for m in members:
        props = m.get("properties", {})
        const = props.get("operation", {}).get("const")
        if const is not None and const not in op_consts:
            op_consts.append(const)
        for k, v in props.items():
            if k != "operation":
                merged_props.setdefault(k, v)  # first wins on collision
    flat["properties"]["proof_operations"]["items"] = {
        "type": "object",
        "properties": {"operation": {"type": "string", "enum": op_consts},
                       **merged_props},
        "required": ["operation"],
        "additionalProperties": False,
    }
    if "edits" in flat["properties"]:
        flat["properties"]["edits"]["items"]["properties"]["proof_operations"] = copy.deepcopy(
            flat["properties"]["proof_operations"])
    return flat


# ============================================================================
# Permission Check (both modes)
# ============================================================================

_MUTATION_TOOLS = frozenset({
    TOOL_EDIT, TOOL_DELETE, TOOL_SUBAGENT, TOOL_CLOSE_SUBAGENT,
    # `request` is channel-routed (it can become the `_suspended_task`) and both its
    # auto-prove-general path (global env) and its constraint path (an amend on a
    # delegated block) mutate the tree — so, like the others, it must be blocked by
    # `_check_tool_permission` while a non-forking interaction is pending (else it
    # would slip past and hit the generic busy-guard instead).
    TOOL_REQUEST_LEMMAS,
})

def _check_tool_permission(session: Session, tool_name: str) -> str | None:
    """Check interaction state. Returns error message or None.

    Uses the unified ``session.pending_interaction`` which covers both
    forking (fork session with ``Role_Interaction``) and non-forking
    (main session with ``_nf_pending_interaction``) paths.

    Fork sessions are additionally restricted to the tools declared in
    ``interaction.fork_allowed_tools``.
    """
    pi = session.pending_interaction
    if pi is not None:
        if tool_name in ANSWER_TOOLS:
            if tool_name == pi.answer_tool_name:
                return None
            answer_tn = session.tool_name(pi.answer_tool_name)
            return (f"Wrong answer tool. Use `{answer_tn}` "
                    f"to answer the current question.")
        if session.fork_pending is not None and tool_name in ALL_PROOF_TOOLS:
            allowed = pi.fork_allowed_tools
            if tool_name not in allowed:
                allowed_list = ", ".join(
                    f"`{session.tool_name(t)}`" for t in allowed)
                answer_tn = session.tool_name(pi.answer_tool_name)
                return (f"Tool `{session.tool_name(tool_name)}` is not allowed. "
                        f"Only {allowed_list} "
                        f"{'is' if len(allowed) == 1 else 'are'} available. "
                        f"Use the `{answer_tn}` tool to submit your answer.")
        if session._nf_pending_interaction is not None:
            if tool_name in _MUTATION_TOOLS:
                answer_tn = session.tool_name(pi.answer_tool_name)
                return (f"An interaction question is pending. "
                        f"Answer it with `{answer_tn}` first.")
        return None
    if tool_name in ANSWER_TOOLS:
        answer_tn = session.tool_name(tool_name)
        return (f"No question pending. The `{answer_tn}` tool can only "
                f"be used when there is a question for you to answer.")
    return None


# ============================================================================
# Tool Logic Functions (shared, no framework dependency)
# ============================================================================

async def _edit_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    _tn = session.tool_name(TOOL_EDIT)
    incoming = _mcp_edit_input.get()
    skipped: list[SkippedSubtree] = []
    if incoming is not None and incoming[0] is session:
        skipped.extend(incoming[2])
        session.log_tool_call(_tn, incoming[1])
    else:
        session.log_tool_call(_tn, args)

    # Tolerant redirect: the LLM sometimes calls `edit` with delete-style args
    # (`action: "delete"` + `target_steps` instead of `target_step`).  Proxy to
    # the real delete handler instead of erroring on missing `target_step`.
    if args.get("edits") is None and args.get("action") == "delete" and "target_steps" in args:
        return await _delete_tool_logic(session, args)

    if args.get("edits") is not None:
        response, is_error = await _edit_batch_logic(session, args)
    else:
        result = await _apply_edit(session, args, skipped)
        if isinstance(result, str):
            session.log_tool_response(_tn, f"ERROR: {result}")
            return result, True
        if skipped:
            session.warnings.extend(_pruning_messages(session, result, skipped))
        response, finished = await P.edit_message(session.root, result, session)
        if finished:
            await session.interrupt()
        is_error = result.failure is not None and result.failure.is_error
        await _after_edit(session, args, is_error)
    session.log_tool_response(_tn, response)
    return response, is_error


def _pruning_messages(session: Session, outcome: EditOutcome, skipped: list[SkippedSubtree],
                      prefix: str = "") -> list[str]:
    messages = [issue.message(outcome, session, path_prefix=prefix) for issue in skipped]
    session._log_meta("EDIT_PRUNED", warnings=messages)
    return messages


async def _apply_edit(session: Session, args: dict, skipped: list[SkippedSubtree]) -> EditOutcome | str:
    """One edit under the caller's channel. A string is a recoverable error."""
    # IsabelleError is caught here (not in ToolExecutor.execute) so it stays a
    # recoverable (msg, True) return: a malformed/ill-typed term in a block
    # statement (HAVE/OBTAIN/Induction/Intro) escapes root.fill/amend as an
    # IsabelleError, and the agent should see it and retry. When enabled, the
    # mutation cooldown also applies here. ConnectionError/EOFError and
    # truly-unexpected exceptions propagate to execute for unified handling.
    try:
        step = args.get("target_step")
        if step is not None:
            step = str(step)
        action = args.get("action")
        if not step:
            error_msg = "target_step must be a non-empty string"
            return error_msg
        if not isinstance(action, str):
            error_msg = "action must be a string"
            return error_msg
        # A worker addresses steps relative to its own scope; map to the absolute
        # tree id for engine calls, but keep `step` (as supplied) for messages.
        abs_step = session._resolve_display_id(step)
        # Edit-lock + worker confinement, unified in `_edit_verdict` (all agents):
        #  - OUT_OF_SCOPE: a worker edit outside its own subtree.
        #  - LOCKED: the target is comparable to a live sub-agent's node. `amend`
        #    only locks on a strict-ancestor sub-agent (it tears down its own
        #    target's worker via `_amend_child`); `fill`/`insert_before` lock on
        #    the whole comparable region. Main is never OUT_OF_SCOPE.
        verdict, blocker = session._edit_verdict(abs_step, action)
        if verdict is EditVerdict.OUT_OF_SCOPE:
            error_msg = ("This step is outside the goal you were asked to prove — you may "
                         "only edit within your own sub-proof. If you need a fact established "
                         "elsewhere, use `request`.")
            return error_msg
        if verdict is EditVerdict.LOCKED:
            assert blocker is not None  # LOCKED always carries the blocking handle
            wstep = session._display_id(blocker.target.id)
            _resume_hint = (
                f"You cannot edit it before you close the sub-agent, but you are "
                f"recommended to resume the sub-agent with your suggestions and let it "
                f"carry out the work. You can resume it by calling `subagent` on step {wstep}.")
            if session.is_worker:
                error_msg = (
                    f"A sub-agent is working on step {wstep}, which overlaps the step you "
                    f"are editing. {_resume_hint}")
            elif action == "amend":
                error_msg = (
                    f"Cannot amend step {step} because it belongs to the scope of "
                    f"the sub-agent on step {wstep}. {_resume_hint}")
            else:
                error_msg = (
                    f"Cannot edit step {step} because a sub-agent is working on step {wstep}, "
                    f"which overlaps step {step}. {_resume_hint}")
            return error_msg
        # Global-lemma delegation gate (opt-in, non-worker-major only): block a
        # fill/insert_before/amend that writes INTO a global declaration's proof
        # body, steering the major to dispatch a sub-agent instead. delete and
        # one-shot inline-proof declarations stay allowed (location-only gate).
        if (session.is_major and not session.is_worker
                and session.gate_global_lemma_proofs):
            _blocked, _gtarget = session._global_lemma_gate(abs_step, action)
            if _blocked and _gtarget is not None:
                error_msg = (
                    "Declaring global lemmas is great though you shouldn't prove a global "
                    "lemma yourself. Dispatch a sub-agent with `subagent` on step "
                    f"{session._display_id(_gtarget.id)} to prove it.")
                return error_msg

        # Preserve the ordinary parser and its sequence checks. On bad
        # arguments, retry the original input bottom-up before any mutation.
        try:
            ops_list = normalize_edit(session, args).get("proof_operations")
            if not isinstance(ops_list, list) or not ops_list:
                error_msg = "proof_operations must be a non-empty array of proof operations"
                return error_msg
            gns = Parse_Op_List(ops_list, "proof_operations")
        except ArgumentError:
            if action == "amend":
                raise  # A partial replacement could delete an existing proof.
            recovered = normalize_edit(session, args, skipped=skipped)
            gns = Parse_Op_List(recovered["proof_operations"], "proof_operations")

        root = session.root
        session.age += 1
        match action:
            case "fill":
                outcome = await root.fill(abs_step, gns)
            case "insert_before":
                outcome = await root.insert_before(abs_step, gns)
            case "amend":
                outcome = await root.amend(abs_step, gns)
            case _:
                error_msg = P.invalid_action_error(action)
                return error_msg

        session.refresh_YAML()
        return outcome
    except IsabelleError as e:
        return f"Isabelle error: {'; '.join(pretty_unicode(err) for err in e.errors)}"
    except InternalError_UnparsedTerm as e:
        return str(e)
    except (InternalError, LMUnreachable):
        raise
    except AoA_Error as e:
        return str(e)


async def _after_edit(session: Session, args: dict, is_error: bool) -> None:
    if not is_error:
        session._session_edit_count += 1
    abs_step = session._resolve_display_id(str(args["target_step"]))
    session.log_proof_tree_snapshot(f"after_{args['action']}_step_{abs_step}")
    depth_exceeded = session._depth_limit_exceeded
    session._depth_limit_exceeded = False
    if depth_exceeded:
        session._depth_limit += 5
        session._retry_count += 1
        session.log_AoA_opr(
            f"Proof tree depth exceeded limit, "
            f"new limit: {session._depth_limit}")
        if session._retry_count >= session.max_retries:
            # The retry budget is used up, this exceedance its last charge:
            # a budget's end, not the agent's own surrender.
            session.settle_quit(ResourceExhausted(
                f"proof tree depth exceeded limit {session._depth_limit - 5}"))
            await session.interrupt()
        else:
            await session.request_restart()



@dataclass
class _BatchItem:
    args: dict
    skipped: list[SkippedSubtree] = field(default_factory=list)
    error: str | None = None
    # A slot and the node eventually inserted into it are different targets.
    anchor: Resolved_Node | Resolved_Slot | None = None


def _edit_target(session: Session, args: dict) -> Resolved_Node | Resolved_Slot | None:
    step = args.get("target_step")
    if not isinstance(step, str) or not step:
        return None
    try:
        return session.root.locate_node_or_slot(session._resolve_display_id(step))
    except NodeNotFound:
        return None  # An earlier item may create this step.


def _batch_items(edits: list) -> list[_BatchItem]:
    items = []
    for edit in edits:
        item = _BatchItem(edit if isinstance(edit, dict) else {})
        if not isinstance(edit, dict) or set(edit) - {"target_step", "action", "proof_operations"}:
            item.error = "Expected a single edit with action, target_step and proof_operations."
        elif not isinstance(edit.get("target_step"), str) or not edit["target_step"]:
            item.error = "target_step must be a non-empty string"
        elif edit.get("action") not in ("fill", "amend", "insert_before"):
            item.error = P.invalid_action_error(str(edit.get("action")))
        items.append(item)
    return items


async def _edit_batch_logic(session: Session, args: dict) -> tuple[str, bool]:
    """One channel, one model tool call, independent commits in input order."""
    edits = args["edits"]
    if not isinstance(edits, list) or not edits:
        return "edits must be a non-empty array.", True
    if any(v is not None for k, v in args.items() if k != "edits"):
        return "Supply either edits or a single edit.", True
    prepared = _mcp_batch.get()
    items = prepared[1] if prepared and prepared[0] is session else _batch_items(edits)
    for item in items:
        if not item.error:
            item.anchor = _edit_target(session, item.args)

    lines: list[str] = []
    pending: list[tuple[int, int, EditOutcome]] = []
    changed = False
    stopped = ""
    for i, item in enumerate(items):
        edit = item.args
        label = f"[{i + 1}] {edit.get('action', '?')} {edit.get('target_step', '?')}"
        if not stopped and i and (session.quit_info is not None or session.check_budget(within_tool=True)):
            stopped = "session stopped"
        if stopped:
            lines.append(f"{label} — not run ({stopped})")
            continue
        if item.error:
            lines.append(f"{label} — failed\n    {item.error}")
            continue
        actual = _edit_target(session, edit)
        if item.anchor is not None and actual != item.anchor:
            lines.append(f"{label} — skipped (target changed)")
            continue
        outcome = await _apply_edit(session, edit, item.skipped)
        details = []
        if isinstance(outcome, str):
            status = "failed"
            details.append(outcome)
        else:
            failure = outcome.failure
            if failure:
                details.append(failure.render(session._display_id, session._postprocess_outbound_text))
            if not outcome.committed:
                status = "failed" if failure else "skipped"
            else:
                changed = True
                parent = outcome.committed[0].parent
                if item.skipped or failure or any(
                        node.status.status in (EvaluationStatus.Status.FAILURE, EvaluationStatus.Status.CANCELLED)
                        for node in outcome.committed):
                    status = "partial"
                elif isinstance(parent, StdBlock) and parent.is_proof_finished():
                    status = "proved"
                else:
                    status = "applied"
            # A rollback may refresh and solve a previously open goal.
            if not session.proof_scope_unfinished_nodes():
                stopped = "proof complete"
                changed = True
            await _after_edit(session, edit, failure is not None and failure.is_error)
        lines.append(f"{label} — {status}")
        details.extend(session.warnings)
        session.warnings.clear()
        lines.extend("    " + line for msg in details for line in msg.splitlines())
        if item.skipped and isinstance(outcome, EditOutcome):
            pending.append((len(lines), i, outcome))
        session._log_meta("EDIT_BATCH_ITEM", index=i, status=status, details=details)
    # Resolve Fill hints against the final tree, as a later item can
    # discharge the hole or replace the block that contained it.
    for pos, i, result in reversed(pending):
        warnings = _pruning_messages(session, result, items[i].skipped, f"edits[{i}].")
        lines[pos:pos] = ["    " + w for w in warnings]
    response, finished = await P.batch_edit_message(session, lines, changed)
    if finished:
        await session.interrupt()
    return response, not changed


def _archive_node(node: Node, session: Session) -> DeletedEntry:
    title = node.quickview_title()
    goal_str = ""
    if isinstance(node, StdBlock):
        try:
            goal = node.goal()
            if goal is not None:
                goal_str = f" | {goal.conclusion.unicode}"
        except Exception:
            pass
    if isinstance(node, StdBlock):
        was_proved = node.is_proof_finished()
    else:
        was_proved = node.status.status == EvaluationStatus.Status.SUCCESS
    proved_str = "proved" if was_proved else "unproved"
    summary = f"{title}{goal_str} [{proved_str}]"
    rendered_yaml = node.print_string(0)
    return DeletedEntry(summary=summary, rendered_yaml=rendered_yaml, was_proved=was_proved)


async def _delete_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    _tn = session.tool_name(TOOL_DELETE)
    session.log_tool_call(_tn, args)
    # IsabelleError caught here (not in execute) so it stays a recoverable
    # (msg, True) return and triggers the optional mutation cooldown. Other
    # exceptions propagate to ToolExecutor.execute for unified handling.
    archive_len_before = len(session.runtime.deleted_archive)
    try:
        target_steps = args.get("target_steps")
        if isinstance(target_steps, str):
            try:
                parsed = json.loads(target_steps)
                target_steps = parsed if isinstance(parsed, list) else [target_steps]
            except (json.JSONDecodeError, ValueError):
                target_steps = [target_steps]
        if isinstance(target_steps, int):
            target_steps = [target_steps]
        if not isinstance(target_steps, list) or not target_steps:
            error_msg = "target_steps must be a non-empty array of strings"
            session.log_tool_response(_tn, f"ERROR: {error_msg}")
            return (error_msg, True)
        session.age += 1
        steps = [str(s) for s in target_steps]
        # A worker addresses steps relative to its scope; map to absolute ids.
        abs_steps = [session._resolve_display_id(s) for s in steps]
        # Worker confinement: a worker may only delete inside its own subtree.
        # (No lock — delete is always allowed and tears down what it removes.)
        for sid in abs_steps:
            verdict, _ = session._edit_verdict(sid, "delete")
            if verdict is EditVerdict.OUT_OF_SCOPE:
                error_msg = ("This step is outside the goal you were asked to prove — you may "
                             "only edit within your own sub-proof. If you need a fact established "
                             "elsewhere, use `request`.")
                session.log_tool_response(_tn, f"ERROR: {error_msg}")
                return (error_msg, True)
        # Locate every unique target once; reused by the large-delete gate and
        # the archive loop. Unfound ids fall through to root.delete's
        # not-found handling below.
        located: dict[str, Node] = {}
        for sid in abs_steps:
            if sid in located:
                continue
            try:
                located[sid] = session.root.locate_node(sid)
            except NodeNotFound:
                pass

        # Large-delete gate: when the targets carry substantial proved work,
        # ask the agent to reconsider before anything is torn down. Skipped
        # without a channel (`launch_interaction` would fork a sub-agent
        # instead of asking inline — e.g. test sessions) and in interaction
        # forks (which must never nest a non-forking interaction; today they
        # cannot reach `delete` at all — this is a defensive guard).
        if session._channel is not None and not session.is_interaction:
            # Stats must not double-count nested targets: keep only targets
            # with no targeted proper ancestor (order-independent).
            nodes = set(located.values())
            entries = [
                (sid, *node.subtree_stats())
                for sid, node in located.items()
                if not any(anc is not node and _is_strict_ancestor(anc, node)
                           for anc in nodes)]
            total = sum(t for _, t, _ in entries)
            proved = sum(p for _, _, p in entries)
            if (proved >= LARGE_DELETE_PROVED_THRESHOLD
                    and total >= LARGE_DELETE_TOTAL_THRESHOLD):
                choice = await session.launch_interaction(
                    Interaction_ConfirmLargeDelete(entries))
                if choice == "cancel":
                    response = P.delete_cancelled_message()
                    session.log_tool_response(_tn, response)
                    return (response, False)
                # choice == "proceed": fall through to the normal delete path.

        archived_indices: list[int] = []
        archived_ids: set[str] = set()
        for sid in abs_steps:
            node = located.get(sid)
            if node is None or sid in archived_ids:
                continue
            idx = len(session.runtime.deleted_archive)
            entry = _archive_node(node, session)
            session.runtime.deleted_archive.append(entry)
            archived_ids.add(sid)
            archived_indices.append(idx)
        try:
            not_found = await session.root.delete(abs_steps)
            if len(not_found) == len(abs_steps):
                del session.runtime.deleted_archive[archive_len_before:]
                noun = "step" if len(not_found) == 1 else "steps"
                shown = ', '.join(session._display_id(s) for s in not_found)
                error_msg = f"Error: {noun} {shown} not found."
                session.log_tool_response(_tn, f"ERROR: {error_msg}")
                return (error_msg, True)
            deleted = [s for s in abs_steps if s not in not_found]
            session.refresh_YAML()
            response, finished = await P.deleted_steps_message(deleted, session.root, session)
            if not_found:
                noun = "step" if len(not_found) == 1 else "steps"
                shown = ', '.join(session._display_id(s) for s in not_found)
                response += f"\nWarning: {noun} {shown} not found and skipped."
            if archived_indices:
                _tn_rr = session.tool_name(TOOL_RECALL_REMOVED)
                if len(archived_indices) == 1:
                    response += f"\nArchived as entry {archived_indices[0]}. Use `{_tn_rr}` to review."
                else:
                    idx_str = ", ".join(str(i) for i in archived_indices)
                    response += f"\nArchived as entries {idx_str}. Use `{_tn_rr}` to review."
            if finished:
                await session.interrupt()
            if deleted:
                session._session_delete_count += 1
            if (not finished
                    and session.is_worker
                    and session._should_struggle_checkpoint()):
                checkpoint_feedback = await _run_struggle_checkpoint(session)
                if checkpoint_feedback is not None:
                    response = response + "\n\n---\n" + checkpoint_feedback
        except AoA_Error as e:
            del session.runtime.deleted_archive[archive_len_before:]
            error_msg = str(e)
            session.log_tool_response(_tn, f"ERROR: {error_msg}")
            return (error_msg, True)
        session.log_tool_response(_tn, response)
        session.log_proof_tree_snapshot("after_delete")
        return (response, False)
    except IsabelleError as e:
        del session.runtime.deleted_archive[archive_len_before:]
        error_msg = f"Isabelle error: {'; '.join(pretty_unicode(err) for err in e.errors)}"
        session.log_tool_response(_tn, f"ERROR: {error_msg}")
        return (error_msg, True)


def _extract_indexes(args: dict) -> list[int]:
    indexes = args.get("indexes")
    if isinstance(indexes, str):
        try:
            indexes = json.loads(indexes)
        except (json.JSONDecodeError, ValueError):
            indexes = None
    if isinstance(indexes, int):
        indexes = [indexes]
    if indexes is not None and not isinstance(indexes, list):
        indexes = None
    return sorted(set(indexes)) if indexes else []

def _extract_instantiations(args: dict) -> list[tuple[str, str]]:
    instantiations = args.get("instantiations")
    if isinstance(instantiations, str):
        try:
            instantiations = json.loads(instantiations)
        except (json.JSONDecodeError, ValueError):
            instantiations = None
    if isinstance(instantiations, dict):
        instantiations = [instantiations]
    if instantiations is not None and not isinstance(instantiations, list):
        instantiations = None
    # Defensively drop malformed items (non-dicts / missing keys) and coerce
    # values to str, mirroring _extract_indexes / _delete_tool_logic — so a
    # malformed answer arg can't crash the handler or send a non-string where
    # ML expects a string (the same failure class as the query bug).
    return [(str(i["variable"]), str(i["term"])) for i in instantiations
            if isinstance(i, dict) and "variable" in i and "term" in i] if instantiations else []


def _parse_answer_payload(tool_name: str, args: dict):
    """Parse raw tool arguments into a typed answer payload.

    Returns the payload on success, or an error message string on unknown tool.
    """
    match tool_name:
        case "answer_indexes":
            return AnswerIndexes(indexes=_extract_indexes(args))
        case "answer_index":
            raw = args.get("index")
            return AnswerIndex(index=raw if isinstance(raw, int) else None)
        case "answer_indexes_or_name":
            return AnswerIndexesOrName(
                indexes=_extract_indexes(args),
                name=args.get("name") or None)
        case "answer_indexes_or_spec":
            return AnswerIndexesOrSpec(
                indexes=_extract_indexes(args),
                statement=args.get("statement") or None)
        case "answer_instantiate":
            return AnswerInstantiate(
                instantiations=_extract_instantiations(args))
        case "answer_refutation":
            return AnswerRefutation(
                accept=bool(args["accept"]),
                reason=args["reason"])
        case "answer_struggle_assessment":
            return AnswerStruggleAssessment(
                is_stuck=bool(args["is_stuck"]),
                summary=args.get("summary", ""))
        case "answer_missing_lemmas":
            raw = args.get("missing_lemmas")
            if isinstance(raw, str):
                try:
                    raw = json.loads(raw)
                except (json.JSONDecodeError, ValueError):
                    raw = None
            # Defensive (mirrors _extract_indexes): keep only dict items so a
            # malformed answer can't crash the logger downstream.
            items = ([i for i in raw if isinstance(i, dict)]
                     if isinstance(raw, list) else [])
            return AnswerMissingLemmas(missing_lemmas=items)
        case "answer_constraint_request":
            raw = args.get("constraints")
            # Defensive (mirrors answer_missing_lemmas): keep only dict items so a
            # malformed answer can't crash the interaction's `answer()`.
            cons = ([i for i in raw if isinstance(i, dict)]
                    if isinstance(raw, list) else [])
            return AnswerConstraintRequest(
                verdict=str(args.get("verdict") or ""),
                constraints=cons,
                reason=str(args.get("reason") or ""))
        case _:
            return f"Unknown answer tool: {tool_name}"


async def _answer_tool_dispatch(session: Session, tool_name: str, args: dict) -> tuple[str, bool]:
    _tn = session.tool_name(tool_name)
    session.log_tool_call(_tn, args)
    # IsabelleError caught here (not in execute) so it stays a recoverable
    # (msg, True) return; other exceptions propagate to ToolExecutor.execute
    # for unified handling.
    try:
        pending = session.fork_pending
        if pending is None or pending.answer.done():
            error_msg = f"No question pending. The `{_tn}` tool can only be used when there is a question for you to answer"
            session.log_tool_response(_tn, f"ERROR: {error_msg}")
            return (error_msg, True)

        allowed = pending.interaction.fork_allowed_tools
        if tool_name not in allowed:
            answer_tools = [t for t in allowed if t in ANSWER_TOOLS]
            error_msg = f"Wrong answer tool. Use: {', '.join(f'`{session.tool_name(t)}`' for t in answer_tools)}"
            session.log_tool_response(_tn, f"ERROR: {error_msg}")
            return (error_msg, True)

        payload = _parse_answer_payload(tool_name, args)
        if isinstance(payload, str):
            session.log_tool_response(_tn, f"ERROR: {payload}")
            return (payload, True)

        try:
            result = await pending.interaction.answer(payload)
        except Interaction_BadAnswer as e:
            error_msg = str(e)
            session.log_tool_response(_tn, f"BAD ANSWER: {error_msg}")
            return (error_msg, True)
        except ContinuingInteraction as exp:
            if exp.new_interaction is None:                       # re-prompt the SAME interaction
                assert exp.new_prompt is not None, \
                    "ContinuingInteraction needs new_prompt or new_interaction"
                session.reprompt_pending_interaction(exp.new_prompt)
                session.log_tool_response(
                    _tn, f"[INTERACTION PROMPT]\n{exp.new_prompt}")
                return (exp.new_prompt, False)
            new_it = exp.new_interaction
            try:
                # Render BEFORE swap. NOTE: a replacement interaction's prompt()
                # must not mutate shared/session state — on the ImmediateAnswer
                # branch below the swap is abandoned, but any such mutation would
                # already have happened and would persist.
                text = await new_it._render_prompt()
            except ImmediateAnswer as ia:                         # replacement resolves without the LLM
                pending.answer.set_result(ia.answer)              # reuse the existing future; do NOT swap
                resolved = IsaTerm.to_unicode(ia.answer)
                session.log_interaction(
                    _tn, f"interaction replaced+resolved: {type(new_it).__name__}")
                session.log_tool_response(_tn, f"[INTERACTION RESOLVED] {resolved}")
                if not session.is_major:
                    await session.interrupt()
                return (resolved, False)
            answer_tn = session.tool_name(new_it.answer_tool_name)
            text += f"\nAnswer the question above by calling the `{answer_tn}` tool."
            session.replace_pending_interaction(new_it, text)     # mode-check (InternalError) + swap
            session.log_interaction(_tn, f"interaction replaced: {type(new_it).__name__}")
            session.log_tool_response(_tn, f"[INTERACTION REPLACED]\n{text}")
            return (text, False)

        pending.answer.set_result(result)
        # ``answer()`` may legitimately return None — surface it as an empty
        # tool response, not the string "None" (``to_unicode`` maps None → "").
        result_str = IsaTerm.to_unicode(result)
        session.log_interaction(_tn, f"interaction answered: {result_str}")
        session.log_tool_response(_tn, f"[INTERACTION RESOLVED] {result_str}")
        if not session.is_major:
            await session.interrupt()
        return (result_str, False)
    except IsabelleError as e:
        error_msg = f"Isabelle error: {'; '.join(pretty_unicode(err) for err in e.errors)}"
        session.log_tool_response(_tn, f"ERROR: {error_msg}")
        return (error_msg, True)


def _line_is_fresh(node: Node, scope_root: Node, is_worker: bool) -> bool:
    """Whether ``node.line`` matches the just-written ``proof.yaml``.

    A full (planner/interaction) render refreshes every node's ``.line``, so any
    located node is reliable. A worker's scoped render
    (``Session.print_proof_scope``) refreshes only ``scope_root``'s *descendants*
    — ``scope_root`` itself, its ancestors and siblings keep a stale ``.line``
    from an earlier full render, into a different layout. So for a worker only a
    strict descendant of ``scope_root`` carries a trustworthy ``.line``; reading
    any other node by step id would slice the scoped file at a wrong offset."""
    if not is_worker:
        return True
    n = node.parent
    while n is not None:
        if n is scope_root:
            return True
        n = n.parent
    return False


def _node_end_line(node: Node, total_lines: int, scope_root: Node) -> int:
    """End line of a node's printed representation (1-indexed, inclusive).

    ``scope_root`` is the node whose subtree was actually rendered to
    ``proof.yaml`` with fresh line numbers: the whole ``root`` for a
    planner/interaction view, but the worker's ``target`` for a scoped worker
    view (``Session.print_proof_scope`` only re-renders ``target.sub_nodes``).
    The recursion stops at ``scope_root``: a node outside the rendered subtree
    (the target's own header, its ancestors, its siblings) keeps a stale
    ``.line`` from an earlier render, so its value must never be used as a
    boundary. Without this guard the *last* child of a worker's target escapes
    the rendered region and reads a sibling's stale line, yielding an end
    before the node's own start (an empty `Line N-(N-1)` read)."""
    if node is scope_root:
        return total_lines
    parent = node.parent
    if parent is None:
        return total_lines
    assert isinstance(parent, NonLeaf_Node)
    idx = next(i for i, c in enumerate(parent.sub_nodes) if c is node)
    if idx + 1 < len(parent.sub_nodes):
        nxt = parent.sub_nodes[idx + 1]
        if nxt.line > 0:
            return nxt.line - 1
    return _node_end_line(parent, total_lines, scope_root)


async def _read_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    """Read proof.yaml around one or more step_ids, or a line number.

    ``step_id`` accepts either a single id or a list of ids; each id is
    rendered as its own segment. A node's bounds come from the proof-tree
    structure (``_node_end_line``), so a segment prints strictly the node's
    own lines — no preceding context, and ``range`` is clamped to the node so
    it never spills into the next node."""
    _tn = session.tool_name(TOOL_READ)
    session.log_tool_call(_tn, args)
    if session._nf_pending_interaction is None:
        session.refresh_YAML()

    # Normalize ``step_id`` to a list (the schema requires an array; a bare
    # scalar is tolerated defensively). Requesting exactly one id keeps the
    # single-id error semantics (abort + small-file fallback).
    raw_step = args.get("step_id")
    if raw_step is None:
        step_ids: list[str] | None = None
    elif isinstance(raw_step, list):
        step_ids = [s for s in (str(x).strip() for x in raw_step) if s] or None
    else:
        s = str(raw_step).strip()
        step_ids = [s] if s else None
    single_step = step_ids is not None and len(step_ids) == 1

    line_num = args.get("line")
    if line_num is not None:
        line_num = int(line_num)
        # ``line`` is 1-indexed; 0 is not a valid line, so treat it as the
        # first line rather than letting ``start - 1 == -1`` wrap to the file's
        # tail (negative ``line`` still indexes from the end intentionally).
        if line_num == 0:
            line_num = 1
    explicit_range = args.get("range")
    range_lines = int(explicit_range or 50)

    yaml_path: str | None = getattr(session, "YAML_path", None)
    if yaml_path is None:
        raise InternalError("Proof state unavailable")

    try:
        with open(yaml_path, encoding="utf-8") as f:
            all_lines = f.readlines()
    except FileNotFoundError:
        raise InternalError("Proof state unavailable")
    if session._nf_pending_interaction is not None:
        # The live tree may be halfway through an edit. Keep the frozen lines
        # and their numbering, suppressing only hints recorded by its writer.
        for number, (hint, fallback) in session._yaml_delegation_lines.items():
            if 1 <= number <= len(all_lines):
                line = all_lines[number - 1]
                if line.lstrip(" ") == hint:
                    all_lines[number - 1] = line.removesuffix(hint) + fallback

    # Whole-file dump when neither a step nor a line is requested.
    if step_ids is None and line_num is None:
        if len(all_lines) > 100:
            error_msg = (
                f"The proof contains {len(all_lines)} lines. "
                "Provide `step_id` or `line number` to read a specific section.")
            session.log_tool_response(_tn, f"ERROR: {error_msg}")
            return (error_msg, True)
        end_line = len(all_lines)
        result = f"[Line 1-{end_line}]\n" + "".join(all_lines)
        session.log_tool_response(_tn, result)
        return (result, False)

    total_lines = len(all_lines)

    # Line-number path (no step ids): read forward from the given line.
    if step_ids is None:
        assert line_num is not None
        start = line_num
        end = start + range_lines
        selected = all_lines[start - 1 : end]
        end_line = start + len(selected) - 1
        result = f"[Line {start}-{end_line}]\n" + "".join(selected)
        session.log_tool_response(_tn, result)
        return (result, False)

    # Step-id path (one or many): one segment per id, strictly node-bounded.
    # ``scope_root`` is the subtree actually rendered to proof.yaml with fresh
    # line numbers (see ``Session.proof_scope_root``); bounds must not be
    # derived from nodes outside it (stale `.line`).
    scope_root: Node = session.proof_scope_root
    def _segment_range(node: Node) -> tuple[int, int, list[str]]:
        """Return the (start, end_line, lines) actually printed for ``node``."""
        node_start = node.line
        node_end = _node_end_line(node, total_lines, scope_root)
        if explicit_range is None:
            end = node_end
        else:
            end = min(node_start + range_lines - 1, node_end)
        end = min(end, total_lines)
        selected = all_lines[node_start - 1 : end]
        end_line = node_start + len(selected) - 1
        return node_start, end_line, selected

    # First pass: resolve/validate each id. Failures become inline warnings;
    # successes record the node and its printed range so the second pass can
    # detect containment.
    entries: list[tuple[str, Any]] = []   # ("warn", text) | ("node", (node, start, end, lines))
    for sid in step_ids:
        # `sid` is worker-relative (as supplied) — keep it for messages, resolve
        # to the absolute tree id for the lookup.
        try:
            node = session.root.locate_node(session._resolve_display_id(sid))
        except NodeNotFound:
            abs_id = session._resolve_display_id(sid)
            try:
                slot = session.root.locate_node_or_slot(abs_id)
            except NodeNotFound:
                slot = None
            if isinstance(slot, Resolved_Slot):
                parent = slot.parent
                if isinstance(parent, StdBlock):
                    goal_info = parent.should_I_show_pending_goal()
                    if goal_info is not None:
                        goal, to_fill = goal_info
                        buf = StringIO()
                        f = MyIO(buf)
                        f.write(f"Step '{sid}' is a filling slot.\n")
                        f.write("pending proof goal:\n")
                        print_goal(goal, 1, False, f, parent._ctxt_of_filling())
                        result_text = buf.getvalue()
                        if single_step:
                            session.log_tool_response(_tn, result_text)
                            return (result_text, False)
                        entries.append(("warn", result_text))
                        continue
                error_msg = (f"Step '{sid}' is a filling slot that has not been "
                             "written yet.")
                if single_step:
                    session.log_tool_response(_tn, f"ERROR: {error_msg}")
                    return (error_msg, True)
                entries.append(("warn", f"WARNING: {error_msg}"))
                continue
            if single_step:
                if total_lines <= 40:
                    result = (f"WARNING: Step '{sid}' doesn't exist.\n"
                              f"[Line 1-{total_lines}]\n" + "".join(all_lines))
                    session.log_tool_response(_tn, result)
                    return (result, False)
                error_msg = (f"Step '{sid}' doesn't exist. "
                             "Read the proof by line number instead.")
                session.log_tool_response(_tn, f"ERROR: {error_msg}")
                return (error_msg, True)
            entries.append(("warn", f"WARNING: Step '{sid}' doesn't exist."))
            continue
        if node.line == 0:
            error_msg = (
                f"Step '{sid}' has no line information (proof not yet printed). "
                "Read by line number instead.")
            if single_step:
                session.log_tool_response(_tn, f"ERROR: {error_msg}")
                return (error_msg, True)
            entries.append(("warn", f"WARNING: {error_msg}"))
            continue
        if not _line_is_fresh(node, scope_root, session.is_worker):
            error_msg = (
                f"Step '{sid}' is outside your current proof scope, "
                "so its location is unavailable.")
            if single_step:
                session.log_tool_response(_tn, f"ERROR: {error_msg}")
                return (error_msg, True)
            entries.append(("warn", f"WARNING: {error_msg}"))
            continue
        start, end_line, selected = _segment_range(node)
        entries.append(("node", (node, start, end_line, selected)))

    # Second pass: a step whose printed range is strictly inside another
    # requested step's printed range is already shown within that enclosing
    # segment, so we print only its header (not its content).
    ranges = [e[1] for e in entries if e[0] == "node"]
    segments: list[str] = []
    for kind, payload in entries:
        if kind == "warn":
            segments.append(payload)
            continue
        node, start, end_line, selected = payload
        disp = session._display_id(node.id)
        contained = any(
            o_node is not node and o_start <= start and end_line <= o_end
            and (o_start < start or o_end > end_line)
            for o_node, o_start, o_end, _ in ranges)
        if contained:
            segments.append(
                f"[Step {disp} is at Line {start}-{end_line}; "
                f"content already shown above]")
        else:
            segments.append(
                f"[Step {disp} is at Line {start}, showing Line "
                f"{start}-{end_line}]\n" + "".join(selected))

    result = "\n".join(segments)
    session.log_tool_response(_tn, result)
    return (result, False)


async def _recall_removed_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    _tn = session.tool_name(TOOL_RECALL_REMOVED)
    session.log_tool_call(_tn, args)

    archive = session.runtime.deleted_archive
    if not archive:
        msg = "The archive is empty — no proof steps have been deleted yet."
        session.log_tool_response(_tn, msg)
        return (msg, False)

    index = args.get("index")
    line_num = args.get("line")
    range_lines = int(args.get("range", 50))

    if index is None and line_num is not None:
        msg = "`line` requires `index`. Call with no arguments to list all entries."
        session.log_tool_response(_tn, f"ERROR: {msg}")
        return (msg, True)

    if index is None:
        lines = []
        for i, entry in enumerate(archive):
            lines.append(f"  {i}: {entry.summary}")
        result = f"Deleted node archive ({len(archive)} entries):\n" + "\n".join(lines)
        session.log_tool_response(_tn, result)
        return (result, False)

    index = int(index)
    if index < 0 or index >= len(archive):
        msg = f"Invalid index {index}. Archive has {len(archive)} entries (0–{len(archive) - 1})."
        session.log_tool_response(_tn, f"ERROR: {msg}")
        return (msg, True)

    entry = archive[index]
    yaml_lines = entry.rendered_yaml.splitlines(keepends=True)
    total = len(yaml_lines)

    if line_num is None:
        header = f"Archived entry {index} ({entry.summary}):\n"
        if total <= 200:
            result = header + entry.rendered_yaml
        else:
            shown = "".join(yaml_lines[:200])
            result = (header + f"[Line 1–200 of {total}]\n" + shown
                      + f"\n... ({total - 200} more lines. Use `line` and `range` to navigate.)")
        session.log_tool_response(_tn, result)
        return (result, False)

    line_num = int(line_num)
    if line_num < 1:
        line_num = 1
    if line_num > total:
        msg = f"Line {line_num} is past the end of the entry ({total} lines)."
        session.log_tool_response(_tn, f"ERROR: {msg}")
        return (msg, True)
    start = line_num
    end = min(start + range_lines - 1, total)
    selected = yaml_lines[start - 1 : end]
    end_line = start + len(selected) - 1
    header = f"Archived entry {index} ({entry.summary}):\n"
    result = header + f"[Line {start}–{end_line} of {total}]\n" + "".join(selected)
    session.log_tool_response(_tn, result)
    return (result, False)


async def _run_struggle_checkpoint(session: Session) -> str | None:
    """Fork an assessment of whether the worker is stuck, and if so park it
    via ``WorkerDifficulty`` so the dispatcher can intervene.

    Returns the dispatcher's feedback string when the worker was parked and
    resumed, or ``None`` if the assessment concluded the worker is not stuck
    (or the assessment fork failed)."""
    from .model import WorkerDifficulty, Role_Worker, MyIO
    if not isinstance(session.role, Role_Worker):
        return None
    handle = session.role.worker_handle
    target = session.role.target
    if handle is None:
        return None

    # Should be unreachable: a worker's own confined edits cannot cancel or fail its
    # own target (`_edit_verdict` confinement + `_body_affects_siblings = False` on an
    # ordinary StdBlock), and the nested-sub-agent cascade is caught at the `subagent`
    # boundary first. If we DO land here, an invariant broke — terminate loudly rather
    # than merely skipping the assessment and letting the worker's next `edit` clone a
    # dead state into the host's fatal handler.
    if await session._terminate_if_region_dead():
        # ABSOLUTE id: `_display_id` is relative to this session's scope root, which
        # in a worker IS the target — it would render as "". Operator log, not agent
        # facing. (Same trap `_terminate_if_region_dead` documents.)
        session.warn_AoA_opr(
            f"struggle checkpoint on a dead region (target {target.id} "
            f"is {target.status.status.value}) — invariant broken; worker terminated")
        return None

    delete_count = session._session_delete_count
    edit_count = session._session_edit_count
    checkpoint_num = session._struggle_checkpoint_count + 1

    interaction = Interaction_StruggleCheckpoint(
        target=target,
        delete_count=delete_count,
        edit_count=edit_count,
        checkpoint_number=checkpoint_num,
    )

    try:
        is_stuck, summary = await session.launch_interaction(interaction)
    except SessionQuit:
        # Not a fork failure — the session stopped. This runs inside a tool call,
        # so let it reach that boundary (ToolExecutor.execute) to be translated.
        raise
    except Exception as e:
        session.warn_AoA_opr(
            f"Struggle checkpoint fork failed: {type(e).__name__}: {e}")
        session._reset_struggle_counters()
        return None

    session._struggle_checkpoint_count = checkpoint_num
    session._reset_struggle_counters()

    if not is_stuck:
        session.log_interaction("struggle_checkpoint",
            f"checkpoint #{checkpoint_num}: not stuck. {summary}")
        return None

    buf = StringIO()
    session.quickview_proof_scope(0, MyIO(buf), allow_dispatch=False)
    quickview = buf.getvalue()
    detail = (
        f"[System checkpoint #{checkpoint_num}] "
        f"After {edit_count} edit calls and {delete_count} delete calls, "
        f"an assessment found this worker is stuck:\n{summary}\n\n"
        f"Current proof state:\n{quickview}")

    fut: asyncio.Future = asyncio.get_running_loop().create_future()
    handle._event_queue.put_nowait(
        WorkerDifficulty(detail=detail, response_future=fut))
    feedback = await fut

    await session._prefetch_worker_premises()
    session.refresh_YAML()
    # Append a notice of any facts the planner added to this worker's scope while it
    # was parked (appended at the end for LLM recency/salience). Reached only when the
    # checkpoint actually parked+resumed the worker, so no extra guard is needed.
    notice = session.consume_new_scope_facts_notice()
    if notice:
        feedback = feedback + "\n\n" + notice
    session.log_interaction("struggle_checkpoint",
        f"checkpoint #{checkpoint_num}: stuck, parked, resumed with: {feedback}")
    return feedback


async def _report_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    _tn = session.tool_name(TOOL_REPORT)
    session.log_tool_call(_tn, args)
    kind = args.get("type", "surrender")
    # Worker-authored: expand its scope-relative step ids to absolute so the
    # detail still reads correctly once surfaced to the (differently-scoped)
    # dispatcher; the dispatcher re-relativizes for its own view.
    detail = session._absolutize_text(args.get("detail", ""))
    if kind not in ("refute", "surrender"):
        msg = f"Invalid type: {kind!r}. Must be `refute` or `surrender`."
        session.log_tool_response(_tn, f"ERROR: {msg}")
        return (msg, True)

    if isinstance(session.role, Role_Worker):
        from .model import WorkerRefute, WorkerSurrender
        handle = session.role.worker_handle
        if handle is None:
            # A worker is always spawned via WorkerHandle, which sets
            # role.worker_handle. A missing handle is a programming error, not a
            # runtime condition to paper over.
            raise InternalError(
                "Role_Worker has no worker_handle (worker must be spawned "
                "via WorkerHandle).")

        if kind == "refute":
            # Stay alive and block until the planning agent reviews the claim.
            fut: asyncio.Future = asyncio.get_running_loop().create_future()
            handle._event_queue.put_nowait(
                WorkerRefute(detail=detail, response_future=fut))
            accepted, review_reason = await fut
            if accepted:
                # No event: the dispatcher adjudicated this refutation itself, so it
                # already knows. `_wind_down_worker` sets the terminal quit_info the
                # agent loop actually breaks on (an interrupt alone would let it
                # retry until its budget exhausts while the planner blocks in
                # `wait_finish`).
                await session._wind_down_worker(Refute(review_reason or detail))
                msg = "Refutation accepted; concluding this goal."
                session.log_tool_response(_tn, msg)
                return (msg, False)
            tail = f" {review_reason}" if review_reason else ""
            msg = (f"Refutation rejected.{tail} Keep working on the goal.")
            session.log_tool_response(_tn, msg)
            return (msg, False)

        # kind == "surrender": terminal — notify the dispatcher, then wind down.
        await session._wind_down_worker(Surrender(detail), WorkerSurrender(detail=detail))
        msg = f"Complaint recorded ({kind})."
        session.log_tool_response(_tn, msg)
        return (msg, False)

    # Role_Major: conclude / restart the planning session.
    if kind == "surrender":
        session._retry_count += 1
        if session._retry_count >= session.max_retries:
            session.settle_quit(Surrender(detail))
            msg = f"Proof attempt concluded ({kind})."
            session.log_tool_response(_tn, msg)
            await session.interrupt()
            return (msg, False)
        msg = "Restarting session with fresh context."
        session.log_tool_response(_tn, msg)
        await session.request_restart()
        return (msg, False)
    # kind == "refute"
    session.settle_quit(Refute(detail))
    msg = f"Proof attempt concluded ({kind})."
    session.log_tool_response(_tn, msg)
    await session.interrupt()
    return (msg, False)


async def _lemma_statement_is_general(state, statement) -> 'tuple[bool, list[str]]':
    """Judge whether a requested lemma (a ``LongStatement``) is GENERAL by term
    structure: every free variable occurring in its ``conclusion`` and in each
    ``premises[].term`` must be declared in ``for_any``, and no schematic variable
    (``?x``) may appear anywhere. Returns ``(is_general, blocking_names)`` — the
    second element lists the offending variable names (undeclared frees, plus any
    schematic base names, deduped in first-seen order) used to build the rejection
    message; empty when general or when the statement does not parse.

    Each term is parsed against ``state`` — the proof state at the global fill slot
    the lemma would occupy (``GlobalEnv._resulting_state_of_all_children()``), so a
    constant from a PRIOR global ``Define`` resolves (not wrongly flagged) while a
    worker-local fix does NOT mask an undeclared reference. A parse failure or an
    uninitialised ``state`` ⟹ non-general (conservative: an unparseable/unanchored
    lemma is never auto-proved; it falls through to the planner-park path)."""
    from .model import InternalError_UnparsedTerm
    if not state.initialized():
        return (False, [])
    declared = {v.get("name") for v in (statement.get("for_any") or [])}
    terms = [statement["conclusion"]]
    terms += [p["term"] for p in (statement.get("premises") or [])]
    blocking: list[str] = []
    for term in terms:
        try:
            _typ, frees, schematics = await state.check_term(term)
        except InternalError_UnparsedTerm:
            return (False, [])
        except IsabelleError as e:
            # `check_term` re-raises a bare IsabelleError for a read_term failure
            # (the ML callback tags it "Unparsed: ..."); a top-level unbound
            # schematic `?x` arrives this way too, so it lands here rather than the
            # `schematics`-set branch below. Treat an "Unparsed" failure as
            # non-general (the lemma can't be cleanly anchored at this slot), but let
            # a genuine infrastructure fault (connection drop, state-not-found, ...)
            # PROPAGATE rather than silently classifying every requested lemma
            # non-general.
            if e.errors and str(e.errors[0]).startswith("Unparsed"):
                return (False, [])
            raise
        # A schematic ?x.i is reported as "?x.i"; its base name `x` is what the
        # agent would declare in for_any (and write as a fixed `x`).
        for s in schematics:
            base = s.unicode.lstrip("?").split(".", 1)[0]
            if base and base not in blocking:
                blocking.append(base)
        for f in frees:
            nm = f.unicode
            if nm not in declared and nm not in blocking:
                blocking.append(nm)
    return (len(blocking) == 0, blocking)


def _requested_lemma_failed_line(name: str, reason: str) -> str:
    """Failed-outcome line, relaying the prover's actual terminal reason."""
    reason = (reason or "").strip()
    if not reason:
        return f"Requested lemma `{name}` could not be established."
    if not reason.endswith((".", "!", "?")):
        reason += "."
    return f"Requested lemma `{name}` could not be established: {reason}"


def _requested_lemma_undeclared_line(name: str, blocking: 'list[str]') -> str:
    """Force-general rejection line: a requested `general_lemmas` item has free
    variables not declared in `for_any`. Singular/plural is COMPUTED (no lazy
    "(s)"); "all its variables" stays plural — it is the rule."""
    vlist = ", ".join(f"`{v}`" for v in blocking)
    noun = "a free variable" if len(blocking) == 1 else "free variables"
    return (f"A general lemma must declare all its variables in `for_any`, but "
            f"the requested `{name}` has {noun} {vlist}.")


async def _request_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    """Dual-role `request`.

    - **Worker (sub-agent)**: a worker→dispatcher channel with two parameters:
      - `general_lemmas`: genuinely GENERAL helper lemmas (every free variable
        declared in `for_any`). FORCE-checked — a non-general item is REJECTED
        upfront (process nothing; the worker resubmits with `for_any` complete),
        never parked. General items are auto-declared in the global env and proved
        by a headless prover, synchronously; the worker resumes with them in scope.
      - `constraints`: conditions the worker's sub-goal needs but was not given
        (the dispatcher under-provisioned it). Each is routed to the DISPATCHER
        via ``WorkerRequestConstraints`` → ``Interaction_ReviewConstraint``
        (resolved IN-LOOP in ``run_until_yield``); on accept for an amendable
        target the condition is added as a premise of the delegated block.
      The worker BLOCKS until both are processed, then KEEPS WORKING — UNLESS the
      processed lemmas/constraints discharge its ENTIRE target scope, in which case
      the response announces completion and the worker terminates via the interrupt
      handshake (conditionally terminal, mirroring `edit`'s finish path).
    - **Planning agent**: a no-argument hint pointing it at the right action —
      formalize and prove the missing lemma under `global` via `edit`/`fill`, or,
      when the global-lemma gate is on, declare it under `global` and dispatch a
      sub-agent to prove it.
    """
    _tn = session.tool_name(TOOL_REQUEST_LEMMAS)
    session.log_tool_call(_tn, args)

    if isinstance(session.role, Role_Worker):
        from .model import (WorkerRequestConstraints, validate, SuggestedLemma,
                            RequestConstraint)
        handle = session.role.worker_handle
        if handle is None:
            raise InternalError(
                "Role_Worker has no worker_handle (worker must be spawned "
                "via WorkerHandle).")
        # Worker-authored: absolutize its relative step ids for the dispatcher.
        detail = session._absolutize_text(args.get("detail", ""))
        general_lemmas = args.get("general_lemmas")
        constraints = args.get("constraints")
        if not general_lemmas and not constraints:
            msg = ("Provide at least one constraint (a condition your sub-goal "
                   "is missing)."
                   if config.DISABLE_REQUEST_GENERAL_LEMMAS else
                   "Provide at least one of `general_lemmas` (helper lemmas to be "
                   "proved by an auto-dispatched sub-agent) or `constraints` "
                   "(conditions your sub-goal is missing).")
            session.log_tool_response(_tn, f"ERROR: {msg}")
            return (msg, True)
        # Don't trust the MCP/SDK JSON-schema (some drivers don't enforce it):
        # validate both argument shapes in Python before reading them.
        try:
            general_lemmas = validate(
                list[SuggestedLemma], general_lemmas or [], "general_lemmas")
            constraints = validate(
                list[RequestConstraint], constraints or [], "constraints")
        except ArgumentError as e:
            msg = str(e)
            session.log_tool_response(_tn, f"ERROR: {msg}")
            return (msg, True)
        # Mirror every requested general lemma into missing_lemmas.yaml — a worker
        # asking for a lemma is a free signal for the external import-expansion
        # loop. Keep the FLAT {name, english, isabelle_statement} shape that loop's
        # watcher reads (tools/missing_lemma_loop/watcher.py), deriving the two
        # strings from the LongStatement; do NOT leak the nested shape into it.
        if general_lemmas:
            session.log_missing_lemmas(
                "request",
                [{"name": l["name"],
                  "english": l["statement"].get("english", ""),
                  "isabelle_statement": l["statement"].get("conclusion", ""),
                  "detail": detail}
                 for l in general_lemmas])

        # Gate: general-lemma requests are disabled for this case. The lemmas were
        # already mirrored into missing_lemmas.yaml above (the external loop's
        # signal is kept); here we DROP them from the auto-prove path and nudge the
        # worker to prove the needed special case directly. Any `constraints` in
        # the same call are still processed below. Emptying the list makes the
        # force-general check and the GENERAL auto-prove loop no-op cleanly.
        gated_general_msg = ""
        if config.DISABLE_REQUEST_GENERAL_LEMMAS and general_lemmas:
            gated_general_msg = config.DISABLED_GENERAL_LEMMA_REQUEST_MSG
            general_lemmas = []

        # Where do auto-proved general lemmas go? They MUST land BEFORE the
        # requesting worker's target so the worker can SEE them (a worker's scope is
        # only the declarative facts of siblings PRECEDING its target —
        # `_all_fixed_facts_before_a_child` stops at the target). A worker on a
        # top-level goal has its target after every global child, so the END of the
        # global env is already before it. But a worker whose target lives INSIDE
        # the global env — a headless prover on a global Have, or a worker on a
        # deferred global Define — would get an end-appended lemma placed AFTER its
        # target, out of scope. For that case insert each lemma immediately before
        # `gl_anchor`, the global-env-direct-child ancestor of the target.
        global_env = session.root.global_env
        _tgt = session.role.target
        gl_anchor = (_tgt if _is_direct_global_decl(_tgt)
                     else _enclosing_global_decl(_tgt))
        # FORCE-GENERAL (all workers): classify each requested lemma against the
        # state at its ACTUAL insertion slot — the anchor's pre-state when inserting
        # in-env (so a constant the anchor or a later global child declares is
        # correctly out of scope), else the global end state. Prior global
        # declarations visible; worker-local fixes excluded. Any non-general item
        # REJECTS the whole call upfront (process nothing) so it resubmits with every
        # free variable declared in `for_any` — the already-general items are then
        # auto-proved cleanly on the retry, with no duplicate global Haves.
        slot_state = (gl_anchor.ml_state if gl_anchor is not None
                      else global_env._resulting_state_of_all_children())
        nongeneral_lines: list[str] = []
        for lem in general_lemmas:
            ok, blocking = await _lemma_statement_is_general(
                slot_state, lem["statement"])
            if not ok:
                if blocking:
                    nongeneral_lines.append(
                        _requested_lemma_undeclared_line(lem["name"], blocking))
                else:
                    # Non-general only because the statement does not parse.
                    nongeneral_lines.append(
                        f"The requested lemma `{lem['name']}` could not be parsed "
                        f"as an Isabelle term.")
        if nongeneral_lines:
            msg = "\n".join(nongeneral_lines)
            session.log_tool_response(_tn, f"ERROR: {msg}")
            return (msg, True)

        outcome_lines: list[str] = []
        any_scope_change = False

        # `root.fill` retargets `session.working_block` to the fill's parent (the
        # global env); save the worker's own working block and restore it after, so
        # the worker's retrieval context (the `query` tool) is unaffected by the
        # global-Have declarations we make here.
        saved_working_block = session.working_block

        # --- GENERAL path: auto-declare a global Have + prove it with a headless
        # prover, synchronously. proved → keep; otherwise → delete + relay reason. ---
        for lem in general_lemmas:
            nm = lem["name"]
            stmt = lem["statement"]
            parsed = Have.gen_single({
                "thought": detail or "requested helper lemma",
                "statement": stmt,
                "name": nm})
            # Land the lemma where the worker can see it (see `gl_anchor` above). An
            # in-env target: insert before the anchor. That re-evaluates the anchor
            # and everything after it (the edit cascade) with the new fact in scope;
            # the anchor keeps its live `worker_handle` (StdBlock._refresh_me_alone
            # never clears it) and re-runs its partial proof against the superset
            # state. Safe for a Have anchor (StdBlock reuses its children) and for a
            # Define anchor (a Define's obligation count comes from its equations,
            # not from preceding global facts, so re-exec stays on the child-reuse
            # branch and the worker's partial proof survives). A mid-cascade Isabelle
            # error would propagate out of insert_before — the same pre-existing
            # exposure the end-append path already carries.
            if gl_anchor is not None:
                # Insert against the held anchor OBJECT, not a re-resolved id
                # string. `insert_before(gl_anchor.id, …)` round-trips the id
                # through `locate_node`, which returns the FIRST sibling matching
                # that local_step — so were a duplicate id ever to exist it would
                # silently retarget the wrong node. We already hold the exact
                # anchor; use it. `insert_before`'s one side effect is setting
                # working_block to the anchor's parent (always the global env
                # here); replicate it so behavior is otherwise identical (the loop
                # saves/restores working_block across all iterations).
                session.working_block = global_env
                fill_outcome = await gl_anchor.insert_before_me([parsed])
            else:
                # Ask the global env for its real open slot rather than assuming
                # dense 1..N numbering. An earlier in-env request (above) may have
                # left a fractional global child via insert_before (e.g. `global.0A`),
                # so `len(sub_nodes)+1` could miss the actual append slot and make the
                # fill spuriously fail. `_id_of_openning_prf_to_fill` returns
                # `global.{incr(last local_step)}` — identical to `len+1` for dense
                # children, correct for fractional ones. (GlobalEnv never ends, so it
                # is always opening ⇒ never None.)
                slot = global_env._id_of_openning_prf_to_fill()
                assert slot is not None  # GlobalEnv is always opening
                fill_outcome = await session.root.fill(slot, [parsed])
            node = fill_outcome.committed[0] if fill_outcome.committed else None
            if node is None or node.status.status == EvaluationStatus.Status.FAILURE:
                # The statement itself is ill-formed / failed to open — no provable
                # node. Clean up a committed-but-failed node and relay the reason.
                reason = ""
                if node is not None:
                    r = node.status.reason
                    reason = r.reason if r is not None else ""
                    await session.root.delete([node.id])
                elif fill_outcome.failure is not None:
                    reason = getattr(fill_outcome.failure, "reason", "") or ""
                outcome_lines.append(_requested_lemma_failed_line(nm, reason))
                continue
            assert isinstance(node, Have)  # just filled a Have at the global slot
            # Defense-in-depth backstop: the Have's beginning op auto-FIXES any
            # undeclared free into for_any, so extra fixes beyond the agent's
            # `_input_for_any` mean the lemma was actually non-general (a predicate
            # false positive). Drop it and report the offending frees.
            if len(node.for_any) > len(node._input_for_any):
                extra = [n.unicode for n, _ in node.for_any[len(node._input_for_any):]]
                await session.root.delete([node.id])
                outcome_lines.append(_requested_lemma_undeclared_line(nm, extra))
                continue
            # Synchronously dispatch the headless prover on the fresh global Have.
            # The node is freshly created under GlobalEnv (disjoint from this
            # worker's target subtree), so it holds no handle and blocks nobody.
            assert node.worker_handle is None
            # One that session Concept's search already closed takes the proved
            # branch without a prover (CONCEPT_A_MINILANG_PLAN 3.3).
            outcome = (WorkerYield.PROVED() if node.is_proof_finished()
                       else await _run_worker_on(session, node, "", [], headless=True))
            # A headless prover yields ONLY terminal outcomes (the difficulty park
            # is skipped for it; refute forks an autonomous adjudicator; a constraint
            # it raises on its OWN global Have is resolved IN-LOOP, never a park). A
            # park kind here would mean that invariant broke — fail loudly.
            #
            # `region_dead` is terminal too, and REACHABLE here: an accepted
            # constraint amends the prover's own global Have in place, and the
            # `_refresh_all_after_me` cascade can leave that target non-SUCCESS, so
            # the prover's own `_terminate_if_region_dead` fires. It falls into the
            # `else` below and is reported as a lemma we could not establish — the
            # right outcome, and `Root.delete` is safe on a dead node (it skips
            # non-SUCCESS refresh points).
            assert outcome.kind in {"proved", "could_not_prove", "surrendered",
                                    "refute_accepted", "region_dead"}, (
                f"headless prover yielded non-terminal {outcome.kind!r}")
            if outcome.kind == "proved" and node.is_proof_finished():
                any_scope_change = True
                # Render the REAL (possibly constraint-amended) statement, not the
                # originally-submitted bare conclusion — a constraint the prover
                # raised on its own global Have may have made it conditional.
                outcome_lines.append(
                    f"Requested lemma `{nm}` has been proved and is now available: "
                    f"{node.conditional_fact_statement()}.")
            else:
                # PROVED ⟺ no unfinished nodes, so proved-but-unfinished cannot
                # happen; surrendered / could_not_prove / refute_accepted /
                # region_dead land here.
                reason = outcome.detail or outcome.reason or ""
                await session.root.delete([node.id])
                outcome_lines.append(_requested_lemma_failed_line(nm, reason))

        session.working_block = saved_working_block

        # An auto-proved general lemma lands in the GlobalEnv, whose
        # `_body_affects_siblings` re-evaluates EVERY top-level goal — which can make
        # an earlier step newly fail and CANCEL this very worker's target. Check that
        # BEFORE the constraints block, not merely before the prefetch below: emitting
        # `WorkerRequestConstraints` hands control to the DISPATCHER, whose
        # `Interaction_ReviewConstraint.answer` calls `Have.add_constraints` ->
        # `_refresh_me_alone` -> executes the target's beginning op from its (now
        # deleted) `ml_state`. That raises `InternalError`, which is not an
        # `IsabelleError`, so `add_constraints`' revert-on-FAILURE never fires and it
        # reaches `call_tool`'s `except Exception: sys.exit(1)`. The crash would run in
        # the dispatcher's coroutine while this worker sleeps on `await fut`, so no
        # check further down could ever stop it. Terminating here means the event is
        # never emitted and the dispatcher never touches the dead state.
        region_dead = await session._terminate_if_region_dead()

        # --- CONSTRAINTS path: route each to the DISPATCHER (the agent that
        # dispatched this worker) for adjudication. The worker BLOCKS until the
        # dispatcher's verdict comes back through run_until_yield's in-loop
        # Interaction_ReviewConstraint (accept → amended in place / restructured;
        # reject → rejection message). ---
        constraint_feedback = ""
        if constraints and not region_dead:
            fut: asyncio.Future = asyncio.get_running_loop().create_future()
            handle._event_queue.put_nowait(
                WorkerRequestConstraints(detail=detail, constraints=constraints,
                                         response_future=fut))
            constraint_feedback = await fut
            any_scope_change = True
            # An accepted constraint amends the target in place; a `_refresh_all_after_me`
            # cascade from it can leave the target itself unusable. Re-check before the
            # prefetch below (no-op if the check above already terminated).
            region_dead = await session._terminate_if_region_dead()

        # New facts may now sit in scope BEFORE this worker's target (auto-proved
        # general Haves) and/or its OWN target may have gained a premise (an
        # accepted constraint) — the premise cache assumed that set immutable.
        # Re-prefetch + refresh proof.yaml so the worker's view (and a later
        # `recall`) reflect them.
        #
        # SKIPPED on a dead region: `_prefetch_worker_premises` resolves the
        # before-target hyps against `target.ml_state`, which the cancel cascade
        # deleted server-side. Everything below this block is ML-safe on a dead region
        # (`has_pending_goal` short-circuits on `not initialized()`), so we fall
        # through to the normal response assembly rather than returning early — an
        # early return would drop the newly-completed-substeps line.
        if any_scope_change and not region_dead:
            await session._prefetch_worker_premises()
            session.refresh_YAML()

        # Worker's-own-target completion, mirroring `edit`'s finish handshake —
        # but UNCONDITIONAL (not gated on any_scope_change): a worker is dispatched
        # only on an UNfinished target, so an empty scope here means this work is
        # genuinely done and the worker should terminate, regardless of whether
        # THIS call is what closed it (a cascade/constraint can close the target on
        # the failed-lemma path, which sets no any_scope_change flag). The absolute
        # `proof_scope_unfinished_nodes()` empty-check is the worker-target signal —
        # a before/after delta is unnecessary because the only way the scope is
        # already empty at entry is a genuinely-finished target (e.g. a `True`-goal
        # block, which carries no obligation), on which terminating is still right.
        # `_write_newly_completed` separately reports newly-proved SUB-steps; it
        # structurally excludes the scope root (== the worker's target), so it never
        # carries the target itself — that is the empty-check's job.
        comp_buf = MyIO(StringIO())
        P._write_newly_completed(session, comp_buf)
        finished = False
        if not session.proof_scope_unfinished_nodes():
            comp_buf.write("Congratulations! All goals are proven.\n")
            finished = True
        completion = comp_buf.getvalue()

        # Assemble ONE synchronous response: per-lemma outcomes, then the
        # constraint verdict, then the completion announcement, then a notice of the
        # BEFORE-TARGET facts now newly in scope (auto-proved general lemmas;
        # appended at the end for LLM recency). The completion line is folded into
        # `parts` (before the "Nothing was processed." fallback) so a genuine
        # completion suppresses the fallback. The constraint-amend of the worker's
        # OWN target is NOT a before-target fact, so the notice does not cover it —
        # `constraint_feedback` states it.
        parts = list(outcome_lines)
        if gated_general_msg:
            parts.insert(0, gated_general_msg)
        if constraint_feedback:
            parts.append(constraint_feedback)
        if completion:
            parts.append(completion.rstrip("\n"))
        feedback = "\n".join(p for p in parts if p)
        notice = session.consume_new_scope_facts_notice(
            banner="The following facts are now available in your scope "
                   "(possibly modified from your original request)")
        if notice:
            feedback = (feedback + "\n\n" + notice) if feedback else notice
        if not feedback:
            feedback = "Nothing was processed."
        session.log_tool_response(_tn, feedback)
        # Whole worker-target scope discharged → terminate this worker now. The
        # driver's end-of-turn gate (proof_scope_unfinished_nodes empty → break →
        # WorkerDone) would catch it next turn regardless; this merely ends the
        # current turn immediately, exactly as `edit` does on `finished`.
        if finished:
            await session.interrupt()
        return (feedback, False)

    # Role_Major: no-argument hint — the planner formalizes the lemma itself.
    global_env = session.root.global_env
    # Real open slot — handles fractional global children a prior in-env
    # insert_before may have left (identical to `len+1` for dense children), so the
    # suggested `edit fill` target is one the planner can actually fill. GlobalEnv
    # never ends ⇒ always opening ⇒ never None. (Mirrors the worker-path slot fix.)
    target_step = global_env._id_of_openning_prf_to_fill()
    assert target_step is not None  # GlobalEnv is always opening
    if (session.is_major and not session.is_worker
            and session.gate_global_lemma_proofs):
        msg = ("You should declare the lemmas you need under `global` and dispatch a "
               f"sub-agent to prove each. Call command `edit` with action `fill` and "
               f"target step `{target_step}` to declare it, then call `subagent` on "
               f"that step to prove it.")
    else:
        msg = ("You should formalize and prove the lemmas you need directly under "
               f"`global`. Call command `edit` with action `fill` and target step "
               f"`{target_step}`.")
    session.log_tool_response(_tn, msg)
    return (msg, False)


async def _run_worker_on(session: Session, node: NonLeaf_Node,
                         suggestions: str, helpful_lemmas: list,
                         *, headless: bool = False) -> 'WorkerYield':
    """Fresh-dispatch core: attach a fresh ``WorkerHandle`` to ``node``, start the
    worker, and drive it to its first yield. Shared by the ``subagent`` tool
    (``headless=False``) and the ``request`` auto-prove-general path
    (``headless=True``). The CALLER owns every pre-check (blocker / orphan / depth)
    and the outcome ``match`` — this helper spans only the create→start→yield core.
    Cost settlement is NOT here: it fires in ``WorkerHandle._run``'s finally /
    ``aclose`` (idempotent), so every caller inherits exactly-once settlement."""
    handle = WorkerHandle(node, session)
    node.worker_handle = handle
    handle.start(suggestions, helpful_lemmas, headless=headless)
    try:
        return await handle.run_until_yield()
    except BaseException:
        # On cancellation/error BEFORE a terminal yield, tear the worker down so its
        # task is cancelled+awaited+settled rather than orphaned. This matters most
        # for the auto-prove-general path, whose node (a global Have under GlobalEnv)
        # lies OUTSIDE the dispatcher's own target subtree, so the dispatcher's normal
        # finally-sweep would not reap it. A normal return — including a PARK yield —
        # keeps the handle alive intentionally and is left untouched.
        await handle.aclose()
        raise


def _subagent_resume_feedback(suggestions: str, helpful_lemmas: list) -> str:
    """Build the feedback string handed to a parked worker on resume. The worker
    must not learn it was ever suspended, so this carries the dispatcher's
    guidance directly with no framing (no "resuming", no "Suggestions:" head)."""
    parts = []
    if suggestions:
        parts.append(suggestions)
    if helpful_lemmas:
        parts.append(f"Helpful lemmas: {', '.join(str(x) for x in helpful_lemmas)}")
    return "\n".join(parts) if parts else "Continue with the proof."


async def _subagent_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    """`subagent`: delegate a sub-goal to a forked worker agent, or resume a parked
    worker on the same node. Available to the main agent AND to workers (nested
    delegation). Drives the worker's event loop (`WorkerHandle.run_until_yield`)
    until it yields control back to the dispatcher (a terminal outcome, a
    constraint-needs-restructure park, or a difficulty park from a system
    checkpoint). When difficulty is yielded, a non-forking
    ``Interaction_DifficultyEvaluation`` asks the dispatcher to continue or abandon
    (auto-cancel + comment)."""
    # An interaction fork never dispatches: `_check_tool_permission` refuses its call
    # before this point, so a fork reaching here is a bug of the permission layer.
    if session.is_interaction:
        raise InternalError("subagent called by an interaction fork")
    _tn = session.tool_name(TOOL_SUBAGENT)
    session.log_tool_call(_tn, args)

    # Set once a leaf/non-goal target redirects to its enclosing goal; prepended
    # to EVERY response below (error or outcome) so the agent always knows which
    # step the sub-agent is actually working on.
    redirect_note = ""

    def _err(msg: str) -> tuple[str, bool]:
        full = redirect_note + msg
        session.log_tool_response(_tn, f"ERROR: {full}")
        return (full, True)

    def _whole_goal_err() -> tuple[str, bool]:
        # Both a missing narrower goal and the entire scope use this message.
        return _err(
            f"Delegating step `{step_id}` would hand the sub-agent the whole "
            f"goal you are responsible for — there is no narrower sub-goal to "
            f"scope it to. You should call `{_tn}` on a specific subgoal like "
            f"Have, Suffices, Obtain etc, or prove the step `{step_id}` "
            f"yourself.")

    step_id = str(args.get("step_id", "")).strip()   # dispatcher-relative (for display)
    if not step_id:
        return _err("`step_id` is required — specify which step to delegate.")
    suggestions = args.get("suggestions", "")
    helpful_lemmas = args.get("helpful_lemmas") or []
    try:
        node, from_slot, target = session._resolve_subagent_step(step_id)
    except NodeNotFound:
        return _err(f"No step `{step_id}` found.")
    if target is None:
        return _whole_goal_err()
    if target is not node or from_slot:
        redirect_note = (f"Instead of step {step_id}, the sub-agent is working "
                         f"on step {session._display_id(target.id)}.\n")
    node = target
    error = session._subagent_target_error(node)
    if error == "failed":
        reason = node.status.reason
        detail = f":\n{reason.reason}" if reason is not None else "."
        return _err(f"That step's own operation failed{detail}\n"
                    f"Fix it before delegating the proof of this step.")
    if error == "cancelled":
        return _err("That step was cancelled by an earlier failure. "
                    "Fix the earlier step first.")
    if error == "proved":
        return _err("That step is already proved.")

    # ⑦ Worker confinement: a worker may only delegate a sub-goal STRICTLY inside
    # its own sub-proof (mirrors the edit-lock's confinement; the dispatch gate
    # below is orthogonal — it guards the antichain, not scope).
    if error == "outside":
        return _err("This step is outside the goal you were asked to prove — you "
                    "may only delegate sub-goals within your own sub-proof.")

    # Re-base suggestion step ids from the dispatcher's namespace into the new
    # worker's (rooted at `node`).  In-scope refs are relativized; refs outside
    # the worker's scope are rejected (it cannot see them) — unless a prior
    # reject on this node armed the one-shot bypass (planner "resubmit verbatim
    # to proceed").  Covers both the start and resume paths below, since both
    # read this same `suggestions` value.
    suggestions, external_refs = session._rebase_suggestion_ids(node, suggestions)
    if external_refs and node.id not in session._subagent_extstep_bypass:
        session._subagent_extstep_bypass.add(node.id)
        ext = ", ".join(external_refs)
        return _err(
            f"Your suggestions reference steps the sub-agent cannot see ({ext}): it "
            f"only sees its own sub-proof. Describe the facts by name (in "
            f"`helpful_lemmas`) or the concrete proof operation instead of citing "
            f"those steps. If this is a false positive, resubmit verbatim to proceed.")
    session._subagent_extstep_bypass.discard(node.id)

    # Resume MY OWN direct sub-agent parked on this node, or start a fresh worker.
    # Either way `node` must not lie inside — or, when starting fresh, over — a
    # DIFFERENT sub-agent I dispatched: that keeps my live handles an antichain and
    # stops me from disturbing a parked worker's territory (including a step that
    # secretly holds a nested grandchild handle I cannot see — `subagent` on it
    # would otherwise "resume" a sub-agent I don't own). `_subagent_blocker` points
    # me at the worker I own and can resume/close. Unexpected errors below are
    # intentionally NOT caught — they propagate to the executor's fatal handler
    # (sys.exit(1)) so latent bugs surface early.
    dispatch, handle = session._subagent_dispatch(node)
    if dispatch == "resume":
        assert handle is not None
        handle.resolve_resume(
            _subagent_resume_feedback(suggestions, helpful_lemmas))
        outcome = await handle.run_until_yield()
    else:
        if dispatch == "overlap":
            assert handle is not None
            return _err(f"A sub-agent is already working on step {session._display_id(handle.target.id)}, which "
                        f"overlaps the step you asked for; this is not allowed.")
        if dispatch == "depth":
            return _err(f"You are too deeply nested to delegate further (limit: "
                        f"{session.SUBAGENT_NESTING_DEPTH} levels of sub-agents). Prove this goal "
                        f"yourself, or simplify the plan.")
        outcome = await _run_worker_on(session, node, suggestions, helpful_lemmas)

    # The worker authored `outcome.detail` with absolute ids (it absolutized them
    # on emission); re-relativize for THIS dispatcher's view (identity for a
    # planner, dispatcher-scope-relative for a nested worker).
    detail_shown = session._postprocess_outbound_text(outcome.detail or "")
    match outcome.kind:
        case "proved":
            msg = "The sub-agent proved the goal."
        case "surrendered":
            msg = (f"The sub-agent surrendered:\n{detail_shown}\n"
                   f"Reconsider the proof plan for this step.")
        case "could_not_prove":
            why = f" (it stopped: {detail_shown})" if outcome.detail else ""
            msg = (f"The sub-agent could not prove the goal{why}.\n"
                   f"Reconsider the proof plan for this step.")
        case "refute_accepted":
            msg = f"The sub-agent argues the goal is unprovable:\n{detail_shown}"
        case "region_dead":
            # The sub-agent's target lost its usable proof state — an earlier step
            # failed (typically after a `request`ed global lemma re-evaluated the
            # tree) and cancelled its region. TERMINAL, not a park: the handle is
            # detached, so "resume" is impossible; a fresh sub-agent must be
            # dispatched once the earlier step is repaired. The proof steps the old
            # sub-agent wrote remain in the tree (`aclose_all_subagents` keeps them),
            # so a new one continues from there rather than starting over.
            msg = (f"The sub-agent on step {session._display_id(node.id)} was "
                   f"terminated for a technical reason. This says nothing about "
                   f"whether its proof approach was wrong — the steps it wrote "
                   f"remain in the tree. You may dispatch a new sub-agent on this "
                   f"step to carry on.")
        case "constraint_needs_restructure":
            # The dispatcher accepted a constraint the sub-agent reported, but the
            # sub-agent's target cannot take it as a premise (Obtain/Suffices) — the
            # proof structure must be reworked. The sub-agent is parked; resuming via
            # `subagent` continues it, `cancel_subagent` drops it.
            accepted = f"\nAccepted condition(s): {detail_shown}" if outcome.detail else ""
            msg = (f"Sub-agent on step {session._display_id(node.id)} is suspended — "
                   f"its sub-goal needs the proof structure reworked.{accepted}\n"
                   f"Adjust the structure, then resume it via "
                   f"`{session.tool_name(TOOL_SUBAGENT)}`, or drop it via "
                   f"`{session.tool_name(TOOL_CLOSE_SUBAGENT)}`.")
        case _:  # "difficulty" — system checkpoint detected worker is struggling
            interaction = Interaction_DifficultyEvaluation(node, detail_shown)
            choice = await session.launch_interaction(interaction)
            if choice == 1:  # abandon
                await node.aclose_all_subagents()
                session.refresh_YAML()
                # Settle the "newly completed" delta HERE. Tearing down the
                # sub-agents can flip the scope's finishedness, but this abandon
                # path does not otherwise flush the delta (unlike `edit`/`delete`).
                # Flushing now attributes any genuine completion to THIS action and
                # marks it announced, so it cannot resurface — misattributed and
                # contradictory — inside a later unrelated edit response (e.g. a
                # failed `fill`). The abandoned node itself stays UNFINISHED (it
                # still has a pending goal), so it is naturally excluded from
                # `Session.newly_completed_topmost`; in the common case this
                # writes nothing.
                buf = MyIO(StringIO())
                buf.write("The sub-agent has been cancelled.\n")
                P._write_newly_completed(session, buf)
                msg = buf.getvalue().rstrip("\n")
            else:  # continue
                msg = (f"Noted. Resume the sub-agent by calling "
                       f"`{session.tool_name(TOOL_SUBAGENT)}` on step "
                       f"{session._display_id(node.id)} with suggestions.")
    # Append the whole-proof outline (mirrors the `edit`/`delete` tools) so the
    # planner sees the tree the worker just mutated without a `recall` round-trip.
    outline, finished = await P.subagent_overall(session.root, session)
    msg = redirect_note + msg + "\n" + outline
    if finished:
        await session.interrupt()

    # A sub-agent's `request` inserts its lemma into the GLOBAL env, so the resulting
    # cascade is Root-wide: it can cancel not only that sub-agent's target but MINE
    # too (I am a worker one level up). Having handed control back to me, I must not
    # keep working on a region that no longer exists — my next `edit` would clone a
    # reset `_state_before_ending_` and kill the host. Terminate and pass control up.
    # Recursion bottoms out at the planner: `Role_Major` has no target, so
    # `is_worker` is False and the helper is a no-op there.
    await session._terminate_if_region_dead()

    session.log_tool_response(_tn, msg)
    return (msg, False)


async def _close_subagent_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    """`cancel_subagent`: terminate a sub-agent YOU dispatched — cascading to any
    workers nested under it — on a PRECISELY named step, keeping the partial proof.
    Available to the main agent AND to workers. Pure exact match — no redirection,
    no ancestor/descendant search: the agent always has the exact worker step id
    (Hint B / the amend-in-scope error), so searching would only risk killing the
    wrong sub-agent. A handle that is not the caller's own direct sub-agent reports
    "no sub-agent here" (immediate-only — a nested grandchild is invisible to it).
    (NO broad try/except per the expose-errors rule — only `NodeNotFound` is caught.)"""
    if session.is_interaction:      # as `_subagent_tool_logic`: refused before this point
        raise InternalError("cancel_subagent called by an interaction fork")
    _tn = session.tool_name(TOOL_CLOSE_SUBAGENT)
    session.log_tool_call(_tn, args)

    def _err(msg: str) -> tuple[str, bool]:
        session.log_tool_response(_tn, f"ERROR: {msg}")
        return (msg, True)

    step_id = str(args.get("step_id", ""))          # dispatcher-relative (for display)
    try:
        node = session.root.locate_node(session._resolve_display_id(step_id))
    except NodeNotFound:
        return _err(f"No step `{step_id}` found.")

    # Pure exact match — NO search up or down. The handle must be MY OWN direct
    # sub-agent on THIS node: a foreign/nested handle (someone else's, or a
    # grandchild I cannot see) reports "no sub-agent here" — from my view it does
    # not exist, mirroring the immediate-only rendering.
    if not (isinstance(node, NonLeaf_Node) and node.worker_handle is not None
            and node.worker_handle.session is session):
        return _err(f"No sub-agent is attached to step {step_id}.")

    # ⑧ Cascade: terminate this sub-agent AND every sub-agent nested under it (a
    # parked sub-sub-agent). Otherwise those deeper handles would be orphaned —
    # invisible to every agent (immediate-only rendering) yet still live tasks.
    # `aclose_all_subagents` closes `node`'s own handle and recurses its subtree
    # (NOT `discard` — `node` STAYS in the tree, keeping its partial proof),
    # cancelling each sub-agent and detaching it WITHOUT reverting, so the
    # `if finished: interrupt()` handshake stays correct. refresh_YAML is REQUIRED
    # (drops the now-stale suspended hint) because aclose bypasses _detach (the only
    # auto-refresh path).
    await node.aclose_all_subagents()
    session.refresh_YAML()

    msg = "The sub-agent is removed."
    session.log_tool_response(_tn, msg)
    return (msg, False)


_REFRESH_COOLDOWN_CALLS = 50


def _refresh_calls_remaining(session: Session, count: int) -> int:
    return max(0, _REFRESH_COOLDOWN_CALLS - (count - session._total_calls_at_last_refresh))


def _refresh_status(session: Session) -> str | None:
    if session.pending_interaction is not None or session.quit_info is not None:
        return None
    remaining = _refresh_calls_remaining(session, session.total_tool_calls)
    return json.dumps({"refresh_calls_remaining": remaining})


def with_refresh_status(session: Session, text: str) -> str:
    status = _refresh_status(session)
    return text if status is None else text + "\n" + status


async def _refresh_tool_logic(session: Session, args: dict, *,
                              calls_before: int | None = None) -> tuple[str, bool]:
    _tn = session.tool_name(TOOL_REFRESH)
    session.log_tool_call(_tn, args)
    if session.fork_pending is not None:
        msg = "Refresh is not applicable in this context."
        session.log_tool_response(_tn, msg)
        return (msg, True)
    if session.quit_info is not None:
        msg = "Cannot refresh — another operation is pending."
        session.log_tool_response(_tn, msg)
        return (msg, True)
    count = session.total_tool_calls if calls_before is None else calls_before
    remaining = _refresh_calls_remaining(session, count)
    if remaining:
        msg = (f"Cannot refresh yet — you must make at least {remaining} more "
               "tool calls first. Keep working: try a different approach.")
        session.log_tool_response(_tn, msg)
        return (msg, True)
    text = (args.get("briefing") or "").strip()
    if not text:
        msg = "The `briefing` field must not be empty."
        session.log_tool_response(_tn, msg)
        return (msg, True)
    session.quit_info = Refresh(briefing=text)
    await session.interrupt()
    msg = "Context refresh initiated."
    session.log_tool_response(_tn, msg)
    return (msg, False)


# ============================================================================
# ToolExecutor — Direct In-Process Tool Dispatch
# ============================================================================

_RO  = ToolAnnotations(read_only_hint=True,  destructive_hint=False, open_world_hint=False)
_MUT = ToolAnnotations(read_only_hint=False, destructive_hint=True,  open_world_hint=False)
_ACT = ToolAnnotations(read_only_hint=False, destructive_hint=False, open_world_hint=False)

_TOOL_SCHEMAS: dict[str, dict[str, Any]] = {
    # `edit` carries no schema here: _tool_schemas_for builds the call's own from
    # the base and the call's user operations (docs/USER_OPERATIONS.md, section 5.3).
    "edit":   {"description": P.EDIT_TOOL_DESCRIPTION, "annotations": _MUT},
    "delete": {"description": "Delete proof steps", "schema": _cc_delete_schema, "annotations": _MUT},
    "query":  {"description": "Search for Isabelle entities by semantic similarity, patterns, or exact name/term. "
                "Use exact_name to look up definitions; "
                "use exact_term to unfold fancy syntax and retrieve semantic explanations; "
                "use description and filters for discovery. "
                "If you fail to find a key lemma, increase `number`, retry with only `description`, "
                "and drop all other constraints like `term_patterns`, `exact_name`, and `name_contains`. "
                "Conversely, if a query returns too many irrelevant results, add the constraints to narrow down. "
                "Some trivial facts (e.g. `prime 7`) may not be found by `query` — declare them "
                "with `Have` and prove them with `Obvious`.",
               "schema": _cc_query_schema, "annotations": _RO},
    "recall": {"description": config.RECALL_DESCRIPTION, "schema": _cc_read_schema, "annotations": _RO},
    "recall_removed": {"description": "Browse proof steps that were archived before deletion.", "schema": _cc_recall_removed_schema, "annotations": _RO},
    "request": {"description": config.request_tool_description(),
                "schema": _cc_request_lemmas_schema, "annotations": _ACT},
    "report": {"description": "Report that the goal is unprovable (refute), or surrender when you have exhausted your strategies.",
                 "schema": _cc_report_schema, "annotations": _ACT},
    "answer_indexes": {"description": "Answer by selecting indexes from the presented options", "schema": _cc_answer_indexes_schema, "annotations": _ACT},
    "answer_index": {"description": "Answer by selecting a single index, or null to skip", "schema": _cc_answer_index_schema, "annotations": _ACT},
    "answer_indexes_or_name": {"description": "Answer by selecting indexes or providing an exact fact name", "schema": _cc_answer_indexes_or_name_schema, "annotations": _ACT},
    "answer_indexes_or_spec": {"description": "Answer by selecting indexes or providing an Isabelle proposition", "schema": _cc_answer_indexes_or_spec_schema, "annotations": _ACT},
    "answer_instantiate": {"description": "Answer by providing schematic-variable instantiations", "schema": _cc_answer_instantiate_schema, "annotations": _ACT},
    "answer_refutation": {"description": "Accept or reject a subagent's claim that the goal is unprovable", "schema": _cc_answer_refutation_schema, "annotations": _ACT},
    "answer_struggle_assessment": {"description": "Internal tool; you will be explicitly prompted when to use it.", "schema": _cc_answer_struggle_assessment_schema, "annotations": _ACT},
    "answer_missing_lemmas": {"description": "Internal tool; you will be explicitly prompted when to use it.", "schema": _cc_answer_missing_lemmas_schema, "annotations": _ACT},
    "answer_constraint_request": {"description": "Internal tool; you will be explicitly prompted when to use it.", "schema": _cc_answer_constraint_request_schema, "annotations": _ACT},
    "subagent": {"description": "Launch or resume a sub-agent to prove a goal or repair a proof in isolation. Call this when a goal is tedious and its proof would derail your main line of reasoning. Also call this to resume a suspended sub-agent." + config.subagent_cost_caution(), "schema": _cc_subagent_schema, "annotations": _ACT},
    "cancel_subagent": {"description": "Permanently cancel and delete a sub-agent you dispatched.", "schema": _cc_close_subagent_schema, "annotations": _ACT},
    "refresh": {"description": "Reset the conversation and start over (the proof tree is kept). "
                "Write a briefing for your future self in `briefing` — "
                "it becomes your only memory. Use when your edits keep failing.",
                "schema": _cc_refresh_schema, "annotations": _ACT},
    "write_memory": {"description":
                "Save an experience or a proof strategy so future proofs can reuse it. "
                "Note: what you save must generalize to a specific class of problems — "
                "not a single one-off goal.",
                "schema": _cc_write_memory_schema, "annotations": _MUT},
}


# Dispatch tools (subagent/cancel_subagent). `_TOOL_SCHEMAS_WORKER` is the full set
# without them, precomputed once at import time; `_tool_schemas_for` decides which
# set a session is advertised. The name `_PLANNER_ONLY_TOOLS` is kept for stability.
_PLANNER_ONLY_TOOLS: frozenset[str] = frozenset({TOOL_SUBAGENT, TOOL_CLOSE_SUBAGENT})
_TOOL_SCHEMAS_WORKER: dict[str, dict[str, Any]] = {
    k: v for k, v in _TOOL_SCHEMAS.items() if k not in _PLANNER_ONLY_TOOLS}


def _omit_gloss(statement: dict) -> None:
    """Only for a copy of a long statement, never a retrieval description."""
    del statement["properties"]["english"]
    statement["required"].remove("english")


def _edit_schema_for(runtime: Runtime) -> dict:
    """The `edit` schema of a call: the base with the `schema_for_call` entry
    of every operation of the call's table that is not a built-in -- Tactic
    when the whitelist is non-empty (docs/TACTIC_DESIGN.md), then the user
    operations -- placed under `$defs/<name>` and a `$ref` to it appended to
    `$defs/Operation.anyOf`, after the built-ins in the order
    `tools/cc_edit.jsonc` lists them and in the table's order among
    themselves, which is name order for the user operations
    (docs/USER_OPERATIONS.md, section 5.3)."""
    schema = copy.deepcopy(BASE_EDIT_SCHEMA)
    # A built-in the call leaves out (Interpret_Locale, by AoA_enable_locale) goes
    # with its definition; shared definitions stay.
    for name in BUILTIN_OPERATIONS.keys() - runtime.operations.keys():
        del schema["$defs"][name]
        schema["$defs"]["Operation"]["anyOf"].remove({"$ref": f"#/$defs/{name}"})
    for name, meta in runtime.operations.items():
        if name not in BUILTIN_OPERATIONS:
            # Match the built-ins even when a plugin declares its fields in
            # another order. Leave the plugin's own schema untouched.
            op = meta.cls.schema_for_call(runtime)
            props = op["properties"]
            bodies = {"proof", "proofs"}  # UserNode sub-proof fields
            ordered = sorted(props, key=lambda k: (k != "operation", k in bodies))
            schema["$defs"][name] = {**op, "properties": {k: props[k] for k in ordered}}
            schema["$defs"]["Operation"]["anyOf"].append({"$ref": f"#/$defs/{name}"})
    defs = schema["$defs"]
    if not runtime.gen_english:
        _omit_gloss(defs["LongStatement"])
        defs["ShortStatement"] = {
            "type": "string",
            "description": "Isabelle/HOL proposition with literal numbers type-annotated",
        }
    if not runtime.gen_thought:
        for name in runtime.operations:
            op = defs[name]
            op["properties"].pop("thought", None)
            if "thought" in op.get("required", ()):
                op["required"] = [key for key in op["required"] if key != "thought"]
        # Plugins can reference Thought under a different property name.
        if "#/$defs/Thought" not in _refs_of(defs):
            del defs["Thought"]
    # Advertise both the original arguments and a non-recursive array of
    # those arguments. Tool providers disallow a union at the schema root.
    single = {k: v for k, v in schema.items() if k != "$defs"}
    schema["properties"] = {**schema["properties"], "edits": {
        "type": "array", "minItems": 1, "items": copy.deepcopy(single),
        "description": "Use instead of the single edit fields. Apply edits in order, "
                       "continue after individual failures and show one final outline.",
    }}
    del schema["required"]
    return schema


def _tool_schemas_for(session: Session) -> dict[str, dict[str, Any]]:
    """Tool schemas advertised to ``session``. ``subagent`` / ``cancel_subagent`` are
    DISPATCH tools, shown to any agent that can delegate — the main agent AND workers
    (nested delegation) — but hidden from a session already at the maximum nesting
    depth. The gate is
    ``Session._can_offer_dispatch_tools``; ``_TOOL_SCHEMAS_WORKER`` keeps its name but
    is simply the full set minus the dispatch tools. An interaction fork is advertised
    the tools of the session that launched it (up the ``parent`` chain, those of the
    first non-interaction session), as ``Session.system_prompt`` does for the system
    prompt, so a fork with context sends the tool list of the conversation it
    continues. It never delegates: ``_check_tool_permission`` refuses a dispatch call
    from it."""
    if session.is_interaction:
        assert session.parent is not None
        return _tool_schemas_for(session.parent)
    can_delegate = session._can_offer_dispatch_tools()
    base = _TOOL_SCHEMAS if can_delegate else _TOOL_SCHEMAS_WORKER
    if not can_delegate and session.is_major:
        # A depth-limited worker can still ask its dispatcher for help.
        # A standalone major has no dispatcher or workers.
        # Only a WorkerHandle can initiate a refutation or constraint review.
        hidden = {TOOL_REQUEST_LEMMAS, TOOL_ANSWER_REFUTATION, TOOL_ANSWER_CONSTRAINT_REQUEST}
        base = {k: v for k, v in base.items() if k not in hidden}
    # Memory feature gates (AoA_enable_write_memory / AoA_enable_read_memory, tree-wide
    # via Runtime), applied here so they hold for every driver (ClaudeCode and Codex
    # build their MCP tool list from here; APIDriver reads it via
    # ToolExecutor.tool_schemas). Write off:
    # write_memory leaves the advertised set entirely. Read off: the "experience"
    # kind leaves `query`'s schema (the retrieval itself is stripped in
    # Minilang_State.semantic_knn_counted).
    if not session.enable_write_memory:
        base = {k: v for k, v in base.items() if k != TOOL_WRITE_MEMORY}
    if not session.enable_read_memory:
        base = {**base, TOOL_SEARCH: {**base[TOOL_SEARCH], "schema": _cc_query_schema_no_experience}}
    # The "proof tactic" kind of `query`, iff the call's tactic whitelist has
    # `query` entries (docs/TACTIC_DESIGN.md): the prompt entries' interpretations
    # are already in the prompt, so a whitelist of those alone offers no kind.
    if any(not entry.in_prompt for entry in session.runtime.tactics.values()):
        base = {**base, TOOL_SEARCH: {**base[TOOL_SEARCH], "schema": _with_enum_value(
            base[TOOL_SEARCH]["schema"], EntityKind.THEOREM.label, PROOF_TACTIC_LABEL)}}
    # The call's `edit` schema, from its operation table: the advertised schema
    # and Parse_Nodes read the same table, so they cannot disagree.
    base = {**base, TOOL_EDIT: {**base[TOOL_EDIT], "schema": _edit_schema_for(session.runtime)}}
    if not session.runtime.gen_english and TOOL_REQUEST_LEMMAS in base:
        request = copy.deepcopy(base[TOOL_REQUEST_LEMMAS])
        if lemmas := request["schema"]["properties"].get("general_lemmas"):
            _omit_gloss(lemmas["items"]["properties"]["statement"])
        base[TOOL_REQUEST_LEMMAS] = request
    # Apply the driver's per-tool schema rewrite (default identity), a pure
    # function of the call's schema: a driver whose model/client needs another
    # form overrides `transform_tool_schema` (see Codex_Driver.transform_tool_schema).
    # Rebuilt non-destructively so the shared `_TOOL_SCHEMAS` dicts stay intact.
    return {name: {**t, "schema": session.transform_tool_schema(name, t["schema"])}
            for name, t in base.items()}


# --- write_memory -------------------------------------------------------------

def _refusal_field(label: str, text: str) -> list[str]:
    """A field of an experience in a refusal: a one-line text after its label,
    a longer one under it, one level deeper."""
    lines = text.strip().split("\n")
    if len(lines) == 1:
        return [f"    - {label}: {lines[0]}"]
    return [f"    - {label}:", *(f"        {line}".rstrip() for line in lines)]


def _render_dup_rejection(session: Session, name: str,
                          matches: 'list[tuple[bytes, Any]]') -> str:
    """[T3] The dedup rejection message: the overlapping experiences plus the
    next-step options; the overwriting option names only what can be
    overwritten, which a declared experience cannot. Agent-facing wording is
    fixed (approved)."""
    from Isabelle_Semantic_Embedding.experience_store import DUPLICATE_THRESHOLD
    wm = session.tool_name(TOOL_WRITE_MEMORY)
    n = len(matches)
    declared = sum(bool(rec.declared) for _uk, rec in matches)
    lines = [
        f"**The memory was NOT written.** {n} existing "
        f"{'experience' if n == 1 else 'experiences'} may overlap "
        f"with yours (semantic relevance > {DUPLICATE_THRESHOLD:g}):",
        "",
    ]
    for _uk, rec in matches:
        if rec.declared:
            lines.append(f"- experience `{rec.name}` (declared in a theory; it cannot be overwritten):")
        else:
            lines.append(f"- experience `{rec.name}`:")
        if rec.interpretation:
            lines += _refusal_field("When to use", rec.interpretation)
        if rec.goal_patterns:
            # stored in ASCII (\<notin> ...), rendered in Unicode; a pattern written
            # over several lines continues under its bullet
            lines.append("    - Goal patterns:")
            lines += [f"        - {_indent_continuation(cleandoc(pretty_unicode(p)), ' ' * 10)}"
                      for p in rec.goal_patterns]
        if rec.experience:
            lines += _refusal_field("Experience", rec.experience)
        lines.append("")
    lines.append(f"- If you are confident yours is genuinely **new** (not covered above), "
                 f"call `{wm}` again with the same name (`{name}`) to save it.")
    if declared == 0:
        lines.append(f"- If one of the above **is** the right memory but is not comprehensive "
                     f"enough, call `{wm}` again using **that memory's exact `name`** to "
                     f"overwrite and improve it.")
    elif declared < n:
        lines.append(f"- If one of the above that can be overwritten **is** the right memory but "
                     f"is not comprehensive enough, call `{wm}` again using **that memory's "
                     f"exact `name`** to overwrite and improve it.")
    lines.append("- Otherwise, don't save this one.")
    return "\n".join(lines)


_INVALID_WRITE_MEMORY_FIELD = {
    "name": "`name` must be a non-empty string.",
    "patterns": "`goal_patterns` must be a non-empty list of Isabelle term pattern strings.",
    "when_to_use": "`goal_description` must be a non-empty string.",
    "experience": "`experience` must be a non-empty string.",
}


async def _write_memory_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    """`write_memory`: save/refresh a reusable proof experience (a strategy for a
    general class of goals; see docs/EXPERIENCE_MEMORY.md), through the engine's
    one entry point ``experience_store.write_experience`` with the category
    ``proof``.  Its state: the experiences this run created
    (``runtime.created_memories``, name -> key, shared by the main agent and its
    workers) and this session's pending refusal as a possible duplicate
    (``session.pending_refusal``).  A write under a name of either is an update;
    a write under the refused name confirms that the experience is new."""
    from Isabelle_Semantic_Embedding.experience_store import (
        write_experience, Saved, Updated, Possible_Duplicate, Empty_Field,
        Unreadable_Patterns, Embedding_Failed)

    _tn = session.tool_name(TOOL_WRITE_MEMORY)
    session.log_tool_call(_tn, args)

    name = args.get("name")
    patterns = args.get("goal_patterns")
    desc = args.get("goal_description")
    experience = args.get("experience")
    if not isinstance(name, str):
        return (_INVALID_WRITE_MEMORY_FIELD["name"], True)
    if not isinstance(patterns, list) or not all(isinstance(p, str) for p in patterns):
        return (_INVALID_WRITE_MEMORY_FIELD["patterns"], True)
    if not isinstance(desc, str):
        return (_INVALID_WRITE_MEMORY_FIELD["when_to_use"], True)
    if not isinstance(experience, str):
        return (_INVALID_WRITE_MEMORY_FIELD["experience"], True)

    # goal_patterns arrive as agent Unicode; model them as IsaTerm so the
    # Unicode<->ASCII boundary is explicit and cannot be skipped. `.ascii` (e.g.
    # `\<notin>`) is the canonical form fed to Isabelle and stored in the record,
    # from which the embedding document text is reconstructed. Passing raw Unicode
    # to Isabelle's inner lexer silently fails to parse (∉ ℚ ¬ ...).
    pats_ascii = [IsaTerm.from_agent(p).ascii for p in patterns]

    ml_state = session.retrieval_state()
    outcome, session.pending_refusal = await write_experience(
        ml_state.connection, ml_state.name, "proof", name, desc, experience, pats_ascii,
        session.runtime.created_memories, session.pending_refusal)
    match outcome:
        case Saved() | Updated():
            session.written_names.append(name)
            verb = "Updated" if isinstance(outcome, Updated) else "Saved"
            return (f"{verb} experience `{name}`.", False)
        case Possible_Duplicate(overlap):
            return (_render_dup_rejection(session, name, overlap), False)
        case Empty_Field(field):
            return (_INVALID_WRITE_MEMORY_FIELD[field], True)
        case Unreadable_Patterns(messages):
            # The ML side self-describes (per-pattern "Could not parse pattern ..."),
            # in ASCII symbols, which IsabelleError rendered before the callback
            # answered them as data.
            return ("\n\n".join(pretty_unicode(m) for m in messages), True)
        case Embedding_Failed():
            return ("**The memory was NOT written.** The embedding service failed; "
                    "try again later.", False)
    raise AssertionError(f"write_experience answered {outcome!r}")


_mcp_edit_input: ContextVar[tuple[Session, dict, list[SkippedSubtree]] | None] = ContextVar(
    "_mcp_edit_input", default=None)
_mcp_batch: ContextVar[tuple[Session, list[_BatchItem]] | None] = ContextVar(
    "_mcp_batch", default=None)


class ToolExecutor:
    """Direct in-process tool dispatch. Used by both MCP server and APIDriver."""

    _count_on_dispatch = False
    _audit_source = "mcp"
    _SEARCH_HINT = (
        "\n\n---\n"
        "Hint: You've spent a while searching. What you need might not be "
        "in the library. Consider shifting focus to writing the proof."
    )
    _SEARCH_HINT_THRESHOLD = 180  # seconds
    _BATCH_CANCEL_MSG = "Cancelled: a prior edit/delete in this batch failed. Review the error before continuing."

    def __init__(self, session: Session, *, count_on_dispatch: bool = False):
        self._session = session
        self._audit_source = "api" if count_on_dispatch else "mcp"
        self._count_on_dispatch = count_on_dispatch or getattr(type(session), "MCP_COUNT_ON_DISPATCH", False)
        self._subagent_lock = asyncio.Lock()
        self._last_mutate_fail_time: float = float("-inf")
        self._channel = InteractionChannel()
        self._suspended_task: asyncio.Task | None = None
        session._channel = self._channel
        # Back-reference so Session-level teardown (the deep restart's
        # `discard_parked_interaction`) can reach the parked-task state, which
        # lives here — under ClaudeCode the executor is otherwise a closure
        # local of `_create_mcp_server`. Same field APIDriver assigns itself.
        session._executor = self

    def _in_mutate_cooldown(self) -> bool:
        return config.ENABLE_MUTATE_COOLDOWN and time() - self._last_mutate_fail_time < 0.7

    async def discard_parked_interaction(self):
        """Discard a tool task parked on a non-forking interaction: cancel and
        await the task, null both state fields, and install a fresh channel on
        the executor AND the session (the only write of that pair outside
        ``__init__``). The resets are one unsplittable unit — dropping any one
        of them wedges the session (mutations refused forever / the loop guard
        disabled / answer tools dead-ended / the two channel references
        diverging)."""
        task, self._suspended_task = self._suspended_task, None
        if task is not None:
            task.cancel()
            # suppress, not a bare await: `_cancel_owned_tasks` may already
            # have cancelled and awaited this very task, and the re-await
            # would raise its CancelledError here.
            with contextlib.suppress(BaseException):
                await task
        self._session._nf_pending_interaction = None
        self._channel = InteractionChannel()
        self._session._channel = self._channel

    def _should_loop_restart(self, session: Session, name: str,
                             arguments: dict) -> bool:
        """Count this proof-tool call toward the runaway-loop guard and report
        whether the main agent has now issued ``LOOP_REPEAT_THRESHOLD`` identical
        calls (same name + arguments) in a row.

        Returns False (no counting) unless: the session is the main agent, no
        restart/refresh is already pending, and no non-forking interaction is
        parked. The parked-interaction skip is deliberate — a restart does not
        cancel ``_suspended_task``, so firing here would strand it and wedge
        every later mutation; repeated answers there are the interaction layer's
        concern. Workers/forks are left to the global budget."""
        if not (session.is_major and session.quit_info is None
                and self._suspended_task is None
                and session._nf_pending_interaction is None):
            return False
        # MCP validates normalized arguments before dispatch. An automatically
        # assigned Have name can change on every insertion of the same edit.
        raw = _mcp_edit_input.get()
        if name == TOOL_EDIT and raw is not None and raw[0] is session:
            arguments = raw[1]
        sig = f"{name}\x00{json.dumps(arguments, sort_keys=True, default=str)}"
        return session._note_repeat(sig)

    # ------------------------------------------------------------------
    # Channel helpers
    # ------------------------------------------------------------------

    async def _race_outbox(self, task: asyncio.Task) -> executor_msg:
        """Await the next outbox message, or propagate task exception.

        Uses ``asyncio.wait`` to race ``outbox.get()`` against the task.
        If the task completes (normally or with an exception) before a
        message appears, the task's result/exception is propagated.
        ``outbox_fut`` is always cancelled on exit if not consumed.
        """
        outbox_fut = asyncio.ensure_future(self._channel.outbox.get())
        try:
            done, _ = await asyncio.wait(
                [outbox_fut, task], return_when=asyncio.FIRST_COMPLETED)
            if task in done and not outbox_fut.done():
                outbox_fut.cancel()
                task.result()
            return outbox_fut.result()
        finally:
            if not outbox_fut.done():
                outbox_fut.cancel()

    async def _run_tool_via_channel(
            self, coro, session: Session, is_edit: bool,
            is_batch: bool = False, *, is_delete: bool = False,
            audit: ToolAudit | None = None) -> tuple[str, bool]:
        """Start *coro* as a Task, communicate via the channel.

        If the tool logic completes without triggering a non-forking
        interaction, the result is returned directly. If an interaction
        fires (``InteractionPrompt`` on the outbox), the task is
        suspended and the prompt returned to the agent.
        """
        if self._suspended_task is not None:
            coro.close()
            if audit is not None:
                audit.end("rejected", "pending_interaction")
            return ("An operation is in progress. "
                    "Answer the pending interaction question first.", True)

        # Adopted by the session so a task suspended on a non-forking
        # interaction is cancelled at session close instead of dangling.
        task = session.adopt_task(asyncio.create_task(coro))
        try:
            msg = await self._race_outbox(task)
        except BaseException:
            task.cancel()
            with contextlib.suppress(BaseException):
                await task
            raise

        match msg:
            case EditResult(text, ie):
                await task
                if config.ENABLE_MUTATE_COOLDOWN and ie and (is_delete or (is_edit and not is_batch)):
                    self._last_mutate_fail_time = time()
                session.last_proof_op_time = time()
                return (text, ie)
            case InteractionPrompt():
                self._suspended_task = task
                return (msg.text, False)
            case InteractionError(text):
                # Protocol invariant violation. An InteractionError is emitted
                # ONLY in reply to a submitted answer (model.py
                # _inline_interaction, after channel.inbox.get()). This is the
                # FIRST handshake call: nothing has been put on the inbox yet
                # (that happens only in _handle_nf_answer), so reaching here
                # means the tool task signalled a bad-answer error before any
                # question was ever asked. The task is now parked on the next
                # inbox.get(); cancel it so it does not dangle, then fail loud.
                task.cancel()
                with contextlib.suppress(BaseException):
                    await task
                raise InternalError(
                    f"InteractionError on first channel handshake "
                    f"(is_edit={is_edit}, is_batch={is_batch}): {text!r}. "
                    f"An InteractionError is only valid as a reply to a "
                    f"submitted answer, but none was submitted on this path — "
                    f"the tool task violated the channel protocol.")
            case _:
                raise InternalError(f"Unexpected channel message: {msg!r}")

    async def _handle_nf_answer(
            self, session: Session, tool_name: str,
            arguments: dict) -> tuple[str, bool]:
        """Handle an answer tool call for a suspended non-forking edit/delete."""
        _tn = session.tool_name(tool_name)
        session.log_tool_call(_tn, arguments)
        task = self._suspended_task
        assert task is not None

        pi = session.pending_interaction
        if pi is None:
            error_msg = f"No interaction pending (internal state error)."
            session.log_tool_response(_tn, f"ERROR: {error_msg}")
            return (error_msg, True)
        if tool_name != pi.answer_tool_name:
            expected = session.tool_name(pi.answer_tool_name)
            error_msg = f"Wrong answer tool. Use `{expected}` to answer the current question."
            session.log_tool_response(_tn, f"ERROR: {error_msg}")
            return (error_msg, True)

        payload = _parse_answer_payload(tool_name, arguments)
        if isinstance(payload, str):
            session.log_tool_response(_tn, f"ERROR: {payload}")
            return (payload, True)

        await self._channel.inbox.put(payload)

        try:
            msg = await self._race_outbox(task)
        except BaseException:
            self._suspended_task = None
            raise

        match msg:
            case InteractionError(text):
                session.log_tool_response(_tn, f"BAD ANSWER: {text}")
                return (text, True)
            case InteractionPrompt(interaction, text):
                session.log_tool_response(_tn, text)
                return (text, False)
            case EditResult(text, ie):
                await task
                self._suspended_task = None
                session.last_proof_op_time = time()
                session.log_tool_response(_tn, text)
                return (text, ie)
            case _:
                raise InternalError(f"Unexpected channel message: {msg!r}")

    # ------------------------------------------------------------------
    # Main dispatch
    # ------------------------------------------------------------------

    async def _reject_budget(self, audit: ToolAudit, reason: str = "budget") -> tuple[str, bool]:
        await self._session.interrupt()
        audit.end("rejected", reason)
        return ("Budget exhausted (time/tool-call limit reached). Halting.", True)

    async def execute(self, name: str, arguments: dict, *,
                      provider_id: str | None = None) -> tuple[str, bool]:
        """Execute a tool call. Returns (result_text, is_error).

        Handles permission checks, cooldown logic, and the search hint.
        Edit, delete, request, and subagent run as channel-connected Tasks
        (supporting non-forking interactions); other tools run inline.
        """
        audit = ToolAudit(self._session, self._audit_source, name, provider_id)
        return await self._execute_audited(name, arguments, audit)

    async def _reserve_slot(self, audit: ToolAudit) -> int | tuple[str, bool]:
        """Return the pre-call counter, or the rejection to send to the caller."""
        session = self._session
        if session.quit_info is not None:
            return await self._reject_budget(audit, "session_quit")
        if session.check_budget():
            return await self._reject_budget(audit)
        # No await between checking and charging the shared budget.
        calls_before = session.total_tool_calls
        session.total_tool_calls = calls_before + 1
        audit.counted()
        return calls_before

    async def _execute_audited(self, name: str, arguments: dict, audit: ToolAudit,
                               calls_before: int | None = None) -> tuple[str, bool]:
        with audit.guard():
            bind_session_context(self._session)
            if self._count_on_dispatch and calls_before is None:
                slot = await self._reserve_slot(audit)
                if not isinstance(slot, int):
                    return slot
                calls_before = slot
            result, is_error = await self._dispatch(name, arguments, audit, calls_before)
            if is_error:
                audit.end("error", "tool_error")
            else:
                audit.end("completed", "returned")
            return result, is_error

    async def _dispatch(self, name: str, arguments: dict, audit: ToolAudit,
                        calls_before: int | None) -> tuple[str, bool]:
        session = self._session

        # Corruption gate, BEFORE logging tool arguments: a lone UTF-16
        # surrogate in tool input (a streaming decode halves a non-BMP char)
        # must never reach the proof tree — a corrupted Statement would poison
        # proof.yaml on every later render. The content is semantically damaged,
        # so we only reject, never repair. Recovery is not our job here: under
        # ClaudeCode the poisoned CLI history 400s on the next request and the
        # driver's Chat_Restart arms trigger the deep restart; the API drivers
        # reject corrupted samples at the ingestion boundary (_checked_chat),
        # so here this gate only sees poison that hid inside an ASCII-escaped
        # arguments string and surfaced when it was parsed.
        if (hit := _find_lone_surrogate(arguments)) is not None:
            corrupt_path, corrupt_value = hit
            session._log_meta("CORRUPTED_TOOL_INPUT", tool=name,
                              path=ascii(corrupt_path), value=ascii(corrupt_value))
            audit.end("rejected", "corrupted_input")
            return ("Input validation error: argument text contains an "
                    "unpaired UTF-16 surrogate.", True)

        # Externally counted MCP drivers retain their per-call gate.
        # Rechecking a reservation here would refuse its last slot.
        if not self._count_on_dispatch and session.check_budget():
            return await self._reject_budget(audit)

        # Runaway-loop guard. A model can get stuck re-issuing the exact same
        # tool call over and over (identical name + arguments), making no
        # progress. Because it never ends its turn, this slips past the
        # between-turn retry limit; only the budget check above would stop it,
        # after burning the whole timeout. When _should_loop_restart reports the
        # main agent has repeated one call LOOP_REPEAT_THRESHOLD times in a row,
        # force a context restart via the shared request_restart() (which resets
        # view-state dedup, then sets quit_info=Restart and interrupts): the
        # driver loop rebuilds a fresh context, breaking the loop.
        if self._should_loop_restart(session, name, arguments):
            session.log_AoA_opr(
                f"Loop detected: {LOOP_REPEAT_THRESHOLD} identical "
                f"`{name}` calls in a row; restarting context")
            session._log_meta("LOOP_RESTART", tool=name)
            await session.request_restart()
            audit.end("rejected", "loop_restart")
            return (f"Loop detected: {LOOP_REPEAT_THRESHOLD} identical calls; "
                    f"restarting context.", True)

        perm_error = _check_tool_permission(session, name)
        if perm_error:
            audit.end("rejected", "permission")
            return (perm_error, True)

        async def run_channel_handler(handler):
            audit.executing()
            r, e = await handler(session, arguments)
            await self._channel.outbox.put(EditResult(r, e))

        is_error = False
        try:
            match name:
                case "edit":
                    if not isinstance(arguments, dict):
                        audit.end("rejected", "invalid_arguments")
                        return ('Expected an edit object or {"edits": [...]}.', True)
                    ops = arguments.get("proof_operations")
                    edits = arguments.get("edits")
                    if isinstance(edits, list) and len(edits) == 1 and isinstance(edits[0], dict):
                        ops = edits[0].get("proof_operations")
                    is_batch = (isinstance(edits, list) and len(edits) > 1) or _is_edit_batch(ops, session)
                    if not is_batch and self._in_mutate_cooldown():
                        result, is_error = self._BATCH_CANCEL_MSG, True
                        session.last_proof_op_time = time()
                        audit.end("cancelled", "cooldown")
                    else:
                        result, is_error = await self._run_tool_via_channel(
                            run_channel_handler(_edit_tool_logic), session,
                            is_edit=True, is_batch=is_batch, audit=audit)
                case "delete":
                    if self._in_mutate_cooldown():
                        result, is_error = self._BATCH_CANCEL_MSG, True
                        session.last_proof_op_time = time()
                        audit.end("cancelled", "cooldown")
                    else:
                        result, is_error = await self._run_tool_via_channel(
                            run_channel_handler(_delete_tool_logic), session,
                            is_edit=False, is_delete=True, audit=audit)
                case n if n in ANSWER_TOOLS:
                    audit.executing()
                    if self._suspended_task is not None:
                        result, is_error = await self._handle_nf_answer(
                            session, n, arguments)
                    else:
                        result, is_error = await _answer_tool_dispatch(
                            session, n, arguments)
                case "query":
                    audit.executing()
                    result, is_error = await _query_tool_logic(session, arguments)
                    if not is_error and isinstance(session.role, Role_Interaction):
                        session.role.searches.append(result)   # resent by a Codex fork on a later attempt
                    # Missing-lemma survey checkpoint: every N successful
                    # `query` TOOL CALLS (not batched sub-queries; errored
                    # calls deliberately don't count — they carry no retrieval
                    # signal; user-confirmed 2026-06-11) per session,
                    # fork a survey asking what the agent searched for but
                    # could not find. Counts planner and worker sessions;
                    # interaction forks are excluded (run_missing_lemma_survey
                    # also guards, this just avoids counting them).
                    if (not is_error
                            and not session.is_interaction
                            and session._missing_lemma_survey_interval > 0):
                        session._query_calls_since_survey += 1
                        if (session._query_calls_since_survey
                                >= session._missing_lemma_survey_interval):
                            await session.run_missing_lemma_survey(
                                "query_interval")
                case "recall":
                    audit.executing()
                    result, is_error = await _read_tool_logic(session, arguments)
                case "recall_removed":
                    audit.executing()
                    result, is_error = await _recall_removed_tool_logic(session, arguments)
                case "request":
                    # Channel-route like `subagent` (it likewise dispatches a worker):
                    # run as a Task so a non-forking interaction raised mid-call (a
                    # constraint adjudication, or a headless prover's own constraint)
                    # can surface to this agent as a suspend-and-answer, instead of
                    # deadlocking on an un-pumped channel. Under `_subagent_lock` to
                    # keep worker dispatch serialized with `subagent`.
                    async with self._subagent_lock:
                        result, is_error = await self._run_tool_via_channel(
                            run_channel_handler(_request_tool_logic), session, is_edit=False, audit=audit)
                    session.last_proof_op_time = time()
                case "report":
                    audit.executing()
                    result, is_error = await _report_tool_logic(session, arguments)
                case "subagent":
                    async with self._subagent_lock:
                        result, is_error = await self._run_tool_via_channel(
                            run_channel_handler(_subagent_tool_logic), session, is_edit=False, audit=audit)
                    session.last_proof_op_time = time()
                case "cancel_subagent":
                    if self._suspended_task is not None:
                        audit.end("rejected", "pending_interaction")
                        result = "Answer the pending interaction question first."
                        is_error = True
                    else:
                        async with self._subagent_lock:
                            audit.executing()
                            result, is_error = await _close_subagent_tool_logic(session, arguments)
                    session.last_proof_op_time = time()
                case "refresh":
                    audit.executing()
                    result, is_error = await _refresh_tool_logic(
                        session, arguments, calls_before=calls_before)
                case "write_memory":
                    audit.executing()
                    result, is_error = await _write_memory_tool_logic(session, arguments)
                    # Logged here rather than inside the tool logic (which every
                    # other tool does for itself) because that logic has five
                    # return points — the feature gate, the dedup rejection, and
                    # three `_persist` calls. Without this the "Saved"/"Updated"
                    # verb never reaches interaction.yaml / meta.jsonl.zst, and a
                    # write_memory call is indistinguishable from a rejected one
                    # in the logs.
                    session.log_tool_response(session.tool_name(name), result)
                case _:
                    audit.end("rejected", "unknown_tool")
                    return (f"Unknown tool: {name}", True)
        except LMUnreachable as e:
            # The LM backend (e.g. the openai-oauth proxy, or its ChatGPT
            # credentials) is unreachable. This can surface here when a fork
            # (interaction sub-agent) makes the failing model call. Convert it to
            # a clean terminal give-up via quit_info — the main loop sees
            # quit_info and stops — instead of letting it fall to the
            # `except Exception: sys.exit(1)` below, which would kill the whole
            # (single-process) host. The main agent loop catches LMUnreachable
            # directly (see driver_api._api_loop).
            session.settle_quit(ResourceUnavailable(detail=str(e)))
            session.log_tool_response(session.tool_name(name), f"LM UNREACHABLE: {e}")
            audit.end("error", "lm_unreachable")
            return (str(e), True)
        except SessionQuit as e:
            # An interaction fork launched from inside this tool call stopped
            # without answering. A tool call is a work boundary: offer the
            # reason back to state on THIS session (the fork's caller — it has
            # to know it should stop too) and end the call; settle_quit may
            # refuse (a standing terminal verdict or pending DeepRestart takes
            # precedence). Same shape as the LMUnreachable arm above, and it
            # must stay ABOVE `except Exception`, whose first act is
            # `sys.exit(1)` under AoA_Debug.
            session.settle_quit(e.quit_info)
            session.log_tool_response(session.tool_name(name),
                                      f"{e.quit_info.reason}: {e}")
            audit.end("error", "session_quit")
            return (str(e), True)
        except (ConnectionError, EOFError):
            audit.end("cancelled", "connection_lost")
            raise asyncio.CancelledError("connection lost")
        except Exception as e:
            msg = f"UNEXPECTED ERROR: {type(e).__name__}: {e}"
            session.log_tool_response(session.tool_name(name), msg)
            if session.runtime.debug:
                sys.exit(1)      # declare [[AoA_Debug]]: surface latent bugs loudly
            # Otherwise take the same rail as the LMUnreachable branch above: a
            # terminal quit_info, which check_budget() honours, instead of taking
            # the whole single-process host down with every concurrent proof on it.
            if isinstance(e, OSError) and e.filename and e.filename == getattr(session, "YAML_path", None):
                msg = "Proof state unavailable"
            session.settle_quit(TechnicalFailure(detail=msg))
            audit.end("error", "technical_failure")
            return (msg, True)

        if name == "query" and not is_error:
            if time() - session.last_proof_op_time >= self._SEARCH_HINT_THRESHOLD:
                result += self._SEARCH_HINT

        return (result, is_error)

    def tool_schemas(self) -> dict[str, dict[str, Any]]:
        """Return {name: {"description": ..., "schema": ...}} for the tools
        advertised to this session (``subagent``/``cancel_subagent`` are dispatch
        tools — for the main agent and workers; an interaction fork is advertised
        the tools of the session that launched it)."""
        return _tool_schemas_for(self._session)


# ============================================================================
# Per-Session MCP Server Creation
# ============================================================================

def _create_mcp_server(session: Session) -> MCPServer:
    """The MCP server of the tools advertised to ``session`` (role-scoped —
    `subagent`/`cancel_subagent` go to dispatchers, the main agent and
    workers; an interaction fork gets the tools of the session that launched
    it), each handler bound to ``session`` via closure.  claude-agent-sdk's
    tool server validates a call's arguments and turns a handler's exception
    into an ``isError`` result, alike on either mcp major."""
    executor = ToolExecutor(session)
    # The SDK validates arguments between tools/call and this session's tool
    # handler. Carry any pre-validation charge across that boundary only.
    reservation: ContextVar[tuple[ToolAudit, int] | None] = ContextVar(
        "mcp_reservation", default=None)

    def handler(name: str):
        async def call(arguments: dict[str, Any]) -> dict[str, Any]:
            bind_session_context(session)
            reserved = reservation.get()
            if reserved is not None:
                reservation.set(None)  # do not propagate into nested tool work
            perm_error = _check_tool_permission(session, name)
            if perm_error:
                audit = reserved[0] if reserved is not None else ToolAudit(session, "mcp", name)
                audit.end("rejected", "permission")
                result, is_error = perm_error, True
            elif reserved is not None:
                result, is_error = await executor._execute_audited(name, arguments, *reserved)
            else:
                result, is_error = await executor.execute(name, arguments)
            content = [{"type": "text", "text": result}]
            if status := _refresh_status(session):
                content.append({"type": "text", "text": status})
            return {"content": content, "is_error": is_error}
        return call

    schemas = _tool_schemas_for(session)
    tools = [SdkMcpTool(name, t["description"], t["schema"], handler(name), t["annotations"])
             for name, t in schemas.items()]
    server = create_sdk_mcp_server(f"proof-{id(session)}", tools=tools)["instance"]
    # The SDK validates before entering our handler. Adapt only edit input
    # and keep the SDK's validator, permissions and advertised schemas intact.
    entry = server.get_request_handler("tools/call")
    assert entry is not None
    edit_schema = schemas[TOOL_EDIT]["schema"]
    flat = "$defs" not in edit_schema
    batch_schema = edit_schema.get("properties", {}).get("edits")
    single = (dict(batch_schema["items"], **{"$defs": edit_schema.get("$defs", {})})
              if batch_schema else edit_schema)
    validator = Draft202012Validator(single)

    def normalize_item(item: _BatchItem, reserved: set[str] | None = None) -> dict:
        raw = item.args
        try:
            normalized = normalize_edit(session, raw, flat=flat, for_mcp=True, reserved=reserved)
        except ArgumentError:
            if raw.get("action") == "amend":
                raise
            normalized = None
        if raw.get("action") != "amend" and (
                normalized is None or not validator.is_valid(normalized)):
            normalized = normalize_edit(session, raw, flat=flat, for_mcp=True, skipped=item.skipped,
                                        sdk_schema=edit_schema, reserved=reserved)
        return normalized

    def reject(text):
        return CallToolResult(is_error=True, content=[TextContent(type="text", text=text)])

    async def call_with_normalized_edit(ctx, params):
        raw = params.arguments
        if (params.name == TOOL_REQUEST_LEMMAS and not session.runtime.gen_english
                and raw and isinstance(raw.get("general_lemmas"), list)):
            args = copy.deepcopy(raw)
            for lemma in args["general_lemmas"]:
                if isinstance(lemma, dict) and isinstance(lemma.get("statement"), dict):
                    lemma["statement"].pop("english", None)
            return await entry.handler(ctx, params.model_copy(update={"arguments": args}))
        if params.name != TOOL_EDIT or not raw:
            return await entry.handler(ctx, params)

        if _find_lone_surrogate(raw):
            return reject("Input validation error: argument text contains an unpaired UTF-16 surrogate.")
        items = None
        skipped: list[SkippedSubtree] = []
        if "edits" in raw and batch_schema:
            if set(raw) != {"edits"} or not isinstance(raw["edits"], list) or not raw["edits"]:
                return reject("Supply either a single edit or a non-empty edits array.")
            # Keep rejected items in the receipt, while the SDK validates
            # every edit that can actually run. Never synthesize a fake edit.
            items = _batch_items(raw["edits"])
            valid = []
            reserved: set[str] = set()
            for item in items:
                if item.error:
                    continue
                try:
                    normalized = normalize_item(item, reserved)
                except ArgumentError as e:
                    item.error = str(e)
                    continue
                error = next(validator.iter_errors(normalized), None)
                if error is not None:
                    item.error = error.message
                    continue
                item.args = normalized
                valid.append(normalized)
            if not valid:
                return reject("\n".join(f"[{i}] failed — {v.error}" for i, v in enumerate(items, 1)))
            args = {"edits": valid}
        else:
            try:
                args = normalize_item(_BatchItem(raw, skipped))
            except ArgumentError as e:
                return reject(str(e))
            if batch_schema:
                error = next(validator.iter_errors(args), None)
                if error is not None:
                    return reject(error.message)

        token = _mcp_edit_input.set((session, raw, skipped))
        batch_token = _mcp_batch.set((session, items) if items else None)
        try:
            return await entry.handler(ctx, params.model_copy(update={"arguments": args}))
        finally:
            _mcp_batch.reset(batch_token)
            _mcp_edit_input.reset(token)

    async def counted_call(ctx, params):
        # ClaudeCode charges every MCP attempt, including those rejected by
        # edit normalization or the SDK before a tool handler is invoked.
        bind_session_context(session)
        audit = ToolAudit(session, "mcp", params.name)
        with audit.guard():
            slot = await executor._reserve_slot(audit)
            if not isinstance(slot, int):
                return reject(slot[0])
            token = reservation.set((audit, slot))
            try:
                result = await call_with_normalized_edit(ctx, params)
                # ToolAudit.end is idempotent. Handled requests already ended
                # their own audit, leaving only pre-dispatch rejections here.
                audit.end("rejected", "validation")
                return result
            finally:
                reservation.reset(token)

    server.add_request_handler("tools/call", entry.params_type,
                               counted_call if executor._count_on_dispatch else call_with_normalized_edit)
    return server


# ============================================================================
# Streamable HTTP App from Low-Level Server
# ============================================================================

class _ManagedMCPApp:
    """ASGI app wrapping a low-level MCP Server with StreamableHTTPSessionManager.

    The manager's ``run()`` context uses anyio task groups internally, so its
    lifecycle must stay within a single asyncio task.  We spawn a dedicated
    background task that keeps the manager alive.
    """

    def __init__(self, mcp_server: MCPServer):
        # a handshake-era session lives until its client ends it
        self._manager = StreamableHTTPSessionManager(app=mcp_server, stateless=False, session_idle_timeout=None)
        self._task: asyncio.Task | None = None
        self._ready = asyncio.Event()
        self._stop_event = asyncio.Event()

    async def start(self):
        self._start_error: BaseException | None = None

        async def _run():
            try:
                async with self._manager.run():
                    self._ready.set()
                    await self._stop_event.wait()
            except BaseException as e:
                self._start_error = e
                self._ready.set()  # unblock start() so it can raise
                raise

        self._task = asyncio.create_task(_run())
        await self._ready.wait()
        if self._start_error is not None:
            raise self._start_error

    async def stop(self):
        if self._task is not None:
            self._stop_event.set()
            try:
                await self._task
            except Exception:
                pass
            self._task = None

    async def __call__(self, scope, receive, send):
        """ASGI interface — delegates to StreamableHTTPSessionManager.handle_request."""
        if scope["type"] in ("http", "websocket"):
            await self._manager.handle_request(scope, receive, send)


# ============================================================================
# ASGI Session Router
# ============================================================================

class _SessionRouter:
    """ASGI middleware that dispatches /mcp/<session_id>/... to per-session apps."""

    def __init__(self):
        self.apps: dict[str, _ManagedMCPApp] = {}
        self.sessions: dict[str, Session] = {}

    async def __call__(self, scope, receive, send):
        if scope["type"] not in ("http", "websocket"):
            return

        path: str = scope["path"]

        for session_id, app in list(self.apps.items()):
            prefix = f"/mcp/{session_id}"
            if path == prefix or path.startswith(prefix + "/"):
                inner_scope = dict(scope)
                inner_scope["path"] = path[len(prefix):] or "/"
                inner_scope["root_path"] = scope.get("root_path", "") + prefix
                await app(inner_scope, receive, send)
                return

        # 404
        if scope["type"] == "http":
            await send({
                "type": "http.response.start",
                "status": 404,
                "headers": [(b"content-type", b"text/plain")],
            })
            await send({
                "type": "http.response.body",
                "body": b"Session not found",
            })


# ============================================================================
# Singleton Multi-Session HTTP Server
# ============================================================================

class ProofMCPHTTPServer:
    """Singleton HTTP server hosting multiple proof sessions on different endpoints."""

    _instance: 'ProofMCPHTTPServer | None' = None
    _lock: asyncio.Lock = asyncio.Lock()

    def __init__(self, port: int = 0):
        self._port = port or self._find_free_port()
        self._router = _SessionRouter()
        self._server: uvicorn.Server | None = None
        self._serve_task: asyncio.Task | None = None
        self._next_id = 0

    def allocate_session_id(self) -> str:
        """Return a short, unique session ID (for HTTP routing, not Claude --session-id)."""
        self._next_id += 1
        return str(self._next_id)

    @classmethod
    async def get_or_create(cls, port: int = 0) -> 'ProofMCPHTTPServer':
        async with cls._lock:
            if cls._instance is None:
                cls._instance = cls(port)
            await cls._instance._ensure_serving()
        return cls._instance

    @staticmethod
    def _find_free_port() -> int:
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
            s.bind(('127.0.0.1', 0))
            return s.getsockname()[1]

    @property
    def port(self) -> int:
        return self._port

    async def register_session(self, session_id: str, session: Session) -> str:
        """Register a proof session. Returns its MCP endpoint URL."""
        mcp_server = _create_mcp_server(session)
        app = _ManagedMCPApp(mcp_server)
        await app.start()
        self._router.apps[session_id] = app
        self._router.sessions[session_id] = session
        return f"http://127.0.0.1:{self._port}/mcp/{session_id}"

    async def unregister_session(self, session_id: str):
        app = self._router.apps.pop(session_id, None)
        self._router.sessions.pop(session_id, None)
        if app is not None:
            await app.stop()

    async def _ensure_serving(self):
        """Start the HTTP server if not already running."""
        if self._serve_task is not None:
            if self._serve_task.done():
                # Previous attempt failed — reset and retry
                self._serve_task = None
                self._server = None
            else:
                return
        config = uvicorn.Config(
            self._router,
            host="127.0.0.1",
            port=self._port,
            log_level="warning",
        )
        self._server = uvicorn.Server(config)
        self._serve_task = asyncio.create_task(self._server.serve())
        # Give uvicorn a moment to bind
        await asyncio.sleep(0.5)
        # Check if server failed to start
        if self._serve_task.done():
            exc = self._serve_task.exception()
            self._serve_task = None
            self._server = None
            if exc is not None:
                raise exc

    async def shutdown(self):
        """Shut down the HTTP server."""
        if self._server is not None:
            self._server.should_exit = True
        if self._serve_task is not None:
            await self._serve_task
        self._serve_task = None
        self._server = None
        ProofMCPHTTPServer._instance = None
