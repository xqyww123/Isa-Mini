"""
Semantic retrieval and query-by-name tool logic.

All semantic search / entity retrieval
functionality lives here.
"""

from __future__ import annotations

import asyncio
import os
import re
import sys
from collections.abc import Awaitable
from io import StringIO
from typing import Any

import json
import jsoncomment

from Isabelle_RPC_Host import IsabelleInterrupt, pretty_unicode
from Isabelle_RPC_Host.position import IsabellePosition
from Isabelle_RPC_Host.universal_key import (
    universal_key, universal_key_of, universal_key_and_name_of, UndefinedEntity)
from Isabelle_Semantic_Embedding.semantics import (
    trunc_expr as _trunc_expr_base,
    trunc_expr,
    _definition_of_name,
    apply_live_name_if_member,
)
from Isabelle_Semantic_Embedding.links import retrieval_closure

from .model import (
    Session, Minilang_State, MyIO, short_name,
    IsabelleError, ArgumentError, TechnicalFailure, SessionQuit,
    EntityKind, print_indent, print_paragraph, print_expression_list,
    Interaction_Retrieve, RetrievedEntity, IsabelleEntity,
    _THEOREM_KINDS, AGENT_EXPR_LIMIT,
    TOOL_SEARCH, InteractiveRetrievalMode,
    InternalError_UnparsedTerm, tn,
    retrieve_entities_with_diagnostics,
)


# Note appended (once per session) whenever a [manual] lemma is shown — both in
# `query` results (`_semantic_search_direct`) and the worker's "Useful lemmas"
# initial-prompt block (`Session._render_useful_lemmas`). A [manual] lemma is a
# real, in-scope theorem that carries no simp/intro/elim role, so automation
# won't apply it on its own.
MANUAL_LEMMA_NOTE = (
    "Lemmas marked with [manual] must be specified manually "
    "for Rewrite/Obvious to use them."
)


# ============================================================================
# Schema Loading
# ============================================================================

_current_dir = os.path.dirname(os.path.abspath(__file__))
_json = jsoncomment.JsonComment()

def _load_schema(filename: str) -> dict:
    with open(os.path.join(_current_dir, "tools", filename), "r", encoding="utf-8") as f:
        return _json.load(f)


# ============================================================================
# Constants
# ============================================================================

BATCHED_SEMANTIC_SEARCH = True

DEFAULT_QUERY_K = 15
MAX_QUERY_K = 50

_cc_query_schema = _load_schema(
    "cc_semantic_search.jsonc" if BATCHED_SEMANTIC_SEARCH
    else "cc_semantic_search_single.jsonc")


def _without_enum_value(schema: Any, value: str) -> Any:
    """``schema`` with ``value`` removed from every ``enum`` listing it. Rebuilt
    non-destructively, so the shared schema dicts stay intact."""
    if isinstance(schema, dict):
        out = {k: _without_enum_value(v, value) for k, v in schema.items()}
        if value in out.get("enum", ()):
            out["enum"] = [e for e in out["enum"] if e != value]
        return out
    if isinstance(schema, list):
        return [_without_enum_value(x, value) for x in schema]
    return schema


# The `query` schema advertised while experience retrieval is off
# (AoA_enable_read_memory=false; PlainAgent always): no "experience" kind.
_cc_query_schema_no_experience = _without_enum_value(_cc_query_schema, EntityKind.EXPERIENCE.label)


def _with_enum_value(schema: Any, in_enum_with: str, value: str) -> Any:
    """``schema`` with ``value`` appended to every ``enum`` that lists
    ``in_enum_with`` (and not yet ``value``); the dual of
    ``_without_enum_value``, rebuilt non-destructively like it."""
    if isinstance(schema, dict):
        out = {k: _with_enum_value(v, in_enum_with, value) for k, v in schema.items()}
        enum = out.get("enum")
        if isinstance(enum, list) and in_enum_with in enum and value not in enum:
            out["enum"] = enum + [value]
        return out
    if isinstance(schema, list):
        return [_with_enum_value(x, in_enum_with, value) for x in schema]
    return schema


# The agent-facing kind label of a proof method (docs/TACTIC_DESIGN.md): the
# `query` schema offers it when the call's tactic whitelist has `query`
# entries, and it is the one label that resolves to EntityKind.METHOD here.
PROOF_TACTIC_LABEL = "proof tactic"


def _kind_of_label(label: str) -> EntityKind:
    """The kind a `kinds` label names, raising KeyError on a label that names
    none -- as EntityKind.from_label does, so each query path keeps its own
    handling of a bad label.  "proof tactic" is METHOD; the internal label of
    METHOD ("proof method") is not accepted from the agent."""
    if label == PROOF_TACTIC_LABEL:
        return EntityKind.METHOD
    kind = EntityKind.from_label(label)
    if kind == EntityKind.METHOD:
        raise KeyError(label)
    return kind


def _query_k(q: dict) -> int:
    k = q.get("number", DEFAULT_QUERY_K)
    if not isinstance(k, int) or k < 1:
        return DEFAULT_QUERY_K
    return min(k, MAX_QUERY_K)


# ============================================================================
# Command Header Parser
# ============================================================================

_COMMAND_HEADER_RE = re.compile(
    r"^\s*(?:private\s+|qualified\s+)?"
    r"(fun|primrec|function|definition|abbreviation|"
    r"datatype|codatatype|record|typedef|type_synonym|"
    r"inductive|inductive_set|coinductive|"
    r"locale|class|subclass|sublocale|interpretation|"
    r"lemma|theorem|corollary|proposition|schematic_goal|"
    r"instantiation|instance|overloading|"
    r"consts|axiomatization|nominal_datatype)\s+"
)


_PROOF_COMMAND_RE = re.compile(
    r"^\s*(?:private\s+|qualified\s+)?"
    r"(?:lemma|lemmas|theorem|corollary|proposition|schematic_goal|by|apply|done)\s"
)

# A declaring-command source is supposed to be a SINGLE Isabelle command.  The
# fetch once handed back a whole theory file as one command (~1270 lines of
# Topological_Spaces leaked through the `query` tool).  Upstream now re-cuts such
# a dump and answers NONE on a miss (PIDE_State.recut_dump_source); this is
# downstream defense-in-depth: the renderer never echoes a whole theory, whatever
# the fetch returns.  The entity's own statement / interpretation is shown either
# way, so suppressing the source loses nothing.
_THEORY_HEADER_RE = re.compile(r"(?m)^\s*theory\s+\S+")
_DEF_SOURCE_MAX_LINES = 100

def _is_whole_theory_source(source: str) -> bool:
    """Whether *source* looks like a whole theory file rather than one command.

    A single declaring command never contains a top-level ``theory NAME``
    header; a whole-file dump always does, and is also far longer than any real
    single-entity command (the line cap is a catch-all for any other
    pathological oversize)."""
    return bool(_THEORY_HEADER_RE.search(source)) or \
        source.count('\n') + 1 > _DEF_SOURCE_MAX_LINES

def _parse_command_header(source: str) -> str:
    """Extract a concise header like ``fun fib`` from Isabelle command source.

    Handles type parameters: ``datatype ('a,'b) tree = ...`` -> ``datatype tree``.
    Fallback: first several words whose total length just exceeds 24 chars.
    """
    def _first_words(text: str) -> str:
        words = text.split()
        parts: list[str] = []
        total = 0
        for w in words:
            parts.append(w)
            total += len(w)
            if total > 24:
                break
        return ' '.join(parts)

    m = _COMMAND_HEADER_RE.match(source)
    if not m:
        return _first_words(source)
    keyword = m.group(1)
    rest = source[m.end():].lstrip()
    # Skip type parameters like ('a, 'b)
    if rest.startswith("(") and "'" in rest[:10]:
        depth = 0
        for i, ch in enumerate(rest):
            if ch == '(':
                depth += 1
            elif ch == ')':
                depth -= 1
            if depth == 0:
                rest = rest[i + 1:].lstrip()
                break
    # Extract the name (first non-whitespace token, strip trailing colons)
    name_match = re.match(r"(\S+)", rest)
    if name_match:
        name = name_match.group(1).rstrip(":")
        return f"{keyword} {name}"
    return _first_words(source)


# ============================================================================
# Display Helpers
# ============================================================================

def _format_with_definition(
    session: Session,
    source: str,
    cmd_pos: IsabellePosition,
    indent: int,
    out,
    *,
    force: bool = False,
) -> None:
    """Write definition source with show-once tracking.

    First time for a given *cmd_pos*: writes full indented source.
    Subsequent times: writes ``associated with `{header}```.
    *force*: bypass the show-once check (for exact_name lookups).
    """
    if not force and cmd_pos in session.seen_commands:
        header = session.seen_commands[cmd_pos]
        print_indent(indent, out)
        out.write(f"associated with `{header}`\n")
    else:
        header = _parse_command_header(source)
        session.seen_commands[cmd_pos] = header
        for line in source.split('\n'):
            print_indent(indent, out)
            out.write(line)
            out.write('\n')

def _trunc_expr(s) -> str:
    from .model import IsaTerm
    return _trunc_expr_base(s.unicode if isinstance(s, IsaTerm) else s, AGENT_EXPR_LIMIT)


async def _format_fetched_entity(
    f: RetrievedEntity,
    buf,
    *,
    prefix: str = "- ",
    indent: int = 0,
    session: Session | None = None,
    ml_state: Minilang_State | None = None,
    def_info: tuple[str, IsabellePosition] | bool | None = None,
    potential_defs: bool = False,
    abbreviation_defs: dict[str, tuple[str, str]] = {},
    force_definition: bool = False,
) -> None:
    """Render a single retrieved entity in unified format.

    ``prefix``: line prefix, e.g. ``"- "`` for final output, ``"{i}. "`` for numbered lists.
    ``indent``: base indentation level.
    ``def_info``: ``True`` to fetch definition via RPC, a pre-fetched tuple to use directly,
    or ``None``/``False`` to skip.  Requires ``session`` for both fetching and show-once tracking.
    ``potential_defs``: if True and entity is a constant, append relevant definitions.
    ``abbreviation_defs``: map from abbreviation full name to (lhs, rhs) pretty-printed strings.
    """
    if f.entity.kind == EntityKind.EXPERIENCE:
        # Experience memory (§7.4 of docs/EXPERIENCE_MEMORY.md): name + WHEN-to-use
        # (interpretation) + how-to-prove payload. No definition / abbreviation /
        # role machinery applies. Both texts may be multi-paragraph, so they go
        # through print_paragraph: single line -> inline after the label; multi
        # line -> a `|` block scalar with the body indented one level deeper.
        print_indent(indent, buf)
        buf.write(f"{prefix}experience `{f.entity.short_name.unicode}`:\n")
        if f.interpretation:
            print_indent(indent + 1, buf)
            buf.write("When to use:")
            print_paragraph(indent + 1, buf, f.interpretation)
        if f.experience:
            print_indent(indent + 1, buf)
            buf.write("Experience:")
            print_paragraph(indent + 1, buf, f.experience)
        return
    exprs = f.entity.expression
    roles = getattr(f.entity, 'roles', [])
    tag = "" if (roles or f.entity.kind not in _THEOREM_KINDS) else " [manual]"
    print_indent(indent, buf)
    if exprs:
        buf.write(f"{prefix}{f.entity.short_name.unicode}{tag}:")
        truncated = print_expression_list(indent + 1, buf, exprs)
    else:
        buf.write(f"{prefix}{f.entity.short_name.unicode}{tag}\n")
        truncated = False
    # The heading has its own guard, independent of f.interpretation: an
    # abbreviation with no interpretation anywhere (heading set, interpretation
    # None) must still announce itself as an abbreviation.
    if f.semantics_heading:
        print_indent(indent + 1, buf)
        buf.write(f"{f.semantics_heading}:\n")
    if f.interpretation and (f.entity.kind not in _THEOREM_KINDS or truncated):
        print_indent(indent + 2 if f.semantics_heading else indent + 1, buf)
        buf.write(f"{f.interpretation}\n")
    # Skip the declaring-command source for theorem collections: the
    # `named_theorems` declaration adds little beyond the entity's name and
    # English interpretation (and often dumps a whole sibling-bundle list),
    # so it is pure noise per the bundle's own description.  Skip it for proof
    # methods too: a tactic is shown by its declared interpretation, never by
    # its `method_setup` source (docs/TACTIC_DESIGN.md).
    if (def_info is True and session is not None
            and f.entity.kind not in (EntityKind.THEOREM_COLLECTION, EntityKind.METHOD)):
        rs = ml_state or session.retrieval_state()
        def_info = await _definition_of_name(rs.connection, f.entity.kind, f.entity.full_name,
                                             ctxt=rs.name)
    if isinstance(def_info, tuple) and session is not None:
        source, cmd_pos = def_info
        if not _PROOF_COMMAND_RE.match(source) and not _is_whole_theory_source(source):
            _format_with_definition(session, source, cmd_pos, indent=indent + 1, out=buf,
                                    force=force_definition)
    if abbreviation_defs and session is not None:
        abbrev_names = f.entity.abbreviation_names
        for aname in abbrev_names:
            if aname in abbreviation_defs and aname not in session.seen_abbreviations:
                session.seen_abbreviations.add(aname)
                lhs, rhs = abbreviation_defs[aname]
                print_indent(indent + 1, buf)
                buf.write(f"where `{_trunc_expr(lhs)}` abbreviates `{_trunc_expr(rhs)}`\n")
    if potential_defs and session is not None and f.entity.kind == EntityKind.CONSTANT:
        try:
            rs = ml_state or session.retrieval_state()
            candidates = await rs.potential_defs_of([f.entity.short_name])
            if candidates:
                seen = session.seen_entities
                print_indent(indent + 1, buf)
                buf.write('Relevant definitions:\n')
                for cand in candidates:
                    if cand.short_name in seen:
                        print_indent(indent + 1, buf)
                        buf.write(f'- {cand.short_name.unicode} (seen)\n')
                    else:
                        cand_expr = _trunc_expr(', '.join(e.unicode for e in cand.expression))
                        print_indent(indent + 1, buf)
                        buf.write(f'- {cand.short_name.unicode}:')
                        print_paragraph(indent + 2, buf, cand_expr)
                        seen.add(cand.short_name)
        except Exception:
            pass


def _format_repeated(
    new_names: 'list[short_name]',
    repeated_names: 'list[short_name]',
    buf,
    *,
    indent: int = 0,
) -> None:
    """Append a note about repeated (already-seen) entity names."""
    if repeated_names:
        print_indent(indent, buf)
        if new_names:
            buf.write(f"{', '.join(n.unicode for n in repeated_names)} are also relevant\n")
        else:
            buf.write(f"{', '.join(n.unicode for n in repeated_names)} are relevant. No new entities found.\n")


# ============================================================================
# Multi-Query Formatting
# ============================================================================

def _format_query_header(q: dict) -> str:
    """Pretty-print a query dict into a header line."""
    parts: list[str] = []
    exact_term = q.get("exact_term", "")
    if exact_term:
        parts.append(f"exact term: {exact_term}")
    exact = q.get("exact_name", "")
    if exact:
        parts.append(f"exact name: {exact}")
    desc = q.get("description") or q.get("long_description") or ""
    if desc:
        parts.append(desc)
    target_type = q.get("target_type", "")
    if target_type:
        parts.append(f"target type: {target_type}")
    for key, label in [
        ("term_patterns", "term patterns"),
        ("type_patterns", "type patterns"),
        ("theories_include", "theories"),
        ("name_contains", "name contains"),
    ]:
        vals = q.get(key, [])
        if vals:
            parts.append(f"{label}: {', '.join(vals)}")
    return "; ".join(parts) if parts else "(no filters)"


# ============================================================================
# Warning Collection / Formatting
# ============================================================================

_KnnQueryResult = tuple[list[RetrievedEntity], list[str], str | None, int]
# (fetched, warnings, error, total) — total = entities matching the filters


def _escape_yxml(text: str) -> str:
    return text.replace("\x05", r"\x05").replace("\x06", r"\x06")


class _FailedQueries(ArgumentError):
    """Only per-query failures can be combined with a successful sibling group."""


def _join_query_results(results: list[str], failures: list[str]) -> str:
    if not results:
        raise _FailedQueries({}, "\n".join(failures))
    return "\n\n".join(results + failures)


async def _run_query[T](q: dict, operation: Awaitable[T]) -> T | _FailedQueries:
    try:
        return await operation
    except IsabelleInterrupt as e:
        raise asyncio.CancelledError("Isabelle interrupted: " + "; ".join(e.errors)) from e
    except IsabelleError as e:
        reason = "; ".join(pretty_unicode(err) for err in e.errors)
    except ArgumentError as e:
        reason = str(e)
    warning = _indent_continuation(f"Warning: {_escape_yxml(reason)}", "    ")
    return _FailedQueries(q, f"Query: {_format_query_header(q)}\n  {warning}")


async def _gather_queries[T](
    jobs: list[tuple[dict, Awaitable[T]]],
) -> tuple[list[dict], list[T], list[str]]:
    outcomes = await asyncio.gather(*(_run_query(q, op) for q, op in jobs))
    queries: list[dict] = []
    results: list[T] = []
    failures: list[str] = []
    for (q, _), outcome in zip(jobs, outcomes):
        if isinstance(outcome, _FailedQueries):
            failures.append(outcome.reason)
        else:
            queries.append(q)
            results.append(outcome)
    return queries, results, failures


def _number_overflow_warning(q: dict) -> str | None:
    """Notice for a ``number`` above MAX_QUERY_K, which ``_query_k`` silently clamps.
    Without it the agent sees an unchanged (already-seen) result set and keeps raising
    ``number``, never learning that the clamp makes every further raise a no-op.
    Skipped for exact lookups, where ``number`` is ignored altogether."""
    if q.get("exact_name") or q.get("exact_term"):
        return None
    n = q.get("number")
    if isinstance(n, int) and n > MAX_QUERY_K:
        return (f"Warning: `number` {n} exceeds the maximum {MAX_QUERY_K}. "
                f"Raising it further has no effect — refine `description`, "
                f"add `term_patterns`/`name_contains`, or try a different query.")
    return None


def _collect_query_warnings(
    knn_results: list[_KnnQueryResult],
) -> list[list[str]]:
    """Collect warnings from each knn result into per-query lists.

    Warnings are de-duplicated (order-preserving) per query: one query enumerates
    several entity kinds (e.g. THEOREM + THEOREM_COLLECTION, see
    ``_augment_kinds_with_theorem_collection``), and each kind's ML callback parses
    the same ``term_patterns`` independently, so a parse failure would otherwise be
    reported once per kind."""
    per_query: list[list[str]] = []
    for _fetched, warnings, error, _total in knn_results:
        qwarns: list[str] = []
        seen: set[str] = set()
        # Render Isabelle \<name> symbols to unicode so the marked snippet matches
        # the unicode entity names shown elsewhere in query output (the 【 】 marker
        # bytes are not Isabelle symbols and pass through untouched).
        if error:
            qwarns.append(f"Warning: {_escape_yxml(pretty_unicode(error))}")
        for w in warnings:
            line = f"Warning: {_escape_yxml(pretty_unicode(w))}"
            if line not in seen:
                seen.add(line)
                qwarns.append(line)
        per_query.append(qwarns)
    return per_query


def _indent_continuation(text: str, indent: str) -> str:
    """Indent continuation lines of *text* by *indent* (first line unchanged)."""
    first, *rest = text.split('\n')
    if not rest:
        return first
    return first + '\n' + '\n'.join(
        (indent + line if line else line) for line in rest)


def _format_warn_lines(
    queries: list[dict],
    per_query_warnings: list[list[str]],
) -> list[str]:
    """Format warnings grouped by query (only queries with warnings)."""
    lines: list[str] = []
    queries_with_warnings = [(q, ws) for q, ws in zip(queries, per_query_warnings) if ws]
    if not queries_with_warnings:
        return lines
    if len(queries) <= 1:
        for _, ws in queries_with_warnings:
            lines.extend(_indent_continuation(w, "  ") for w in ws)
    else:
        for q, ws in queries_with_warnings:
            lines.append(f"Query: {_format_query_header(q)}")
            lines.extend(f"  {_indent_continuation(w, '    ')}" for w in ws)
    return lines


def _has_structural_filter(q: dict) -> bool:
    """Whether a query carries a structural filter that makes the total match
    count (XX) meaningful. A bare semantic query (no filters) matches the whole
    corpus, so its XX is noise and omitted."""
    return bool(q.get("term_patterns") or q.get("type_patterns")
                or q.get("theories_include") or q.get("name_contains")
                or q.get("target_type"))


def _more_available_clause(q: dict, total: int, k: int) -> str:
    """Tell the agent that raising ``number`` would yield more, and only when it
    actually would. Two guards, both load-bearing:

    ``total - k <= MAX_QUERY_K`` — ``total`` is the whole candidate pool, so a bare
    semantic query (no structural filter) has a pool the size of the corpus. Reporting
    its remainder would read as "hundreds of thousands more available" and invite the
    very ``number`` ratchet this clause exists to stop. Capping at MAX_QUERY_K keeps
    the clause to pools that raising ``number`` can plausibly drain.

    ``k < MAX_QUERY_K`` — at the cap, ``number`` cannot be raised at all, so the advice
    would be unfollowable; the overflow warning takes over on the agent's next attempt.

    Skipped for exact lookups, which ignore ``number`` and are never truncated to it."""
    if q.get("exact_name") or q.get("exact_term"):
        return ""
    remaining = total - k
    if 0 < remaining <= MAX_QUERY_K and k < MAX_QUERY_K:
        return f" {remaining} more available — raise `number` (max {MAX_QUERY_K})."
    return ""


def _format_search_summary(q: dict, total: int, k: int, new: int,
                           before_names: 'list[short_name]',
                           verbose: bool) -> str:
    """One-line per-query count summary: how many entities match the filters
    (XX, only when the query is filtered), how many are new this call (YY),
    which were already shown earlier, and whether raising ``number`` would yield
    more. The first few lines per session use a self-explanatory phrasing; the
    rest a terse one."""
    show_xx = _has_structural_filter(q)
    before = len(before_names)
    if before_names:
        if before <= 5:
            names_suffix = ": " + ", ".join(n.unicode for n in before_names)
            end = "."
        else:
            names_suffix = ": " + ", ".join(n.unicode for n in before_names[:5]) + "..."
            end = ""
    else:
        names_suffix = ""
        end = "."
    k_shown = f" {k} shown" if k < total else ""
    more = _more_available_clause(q, total, k)
    if verbose:
        tail = f"{new} new, {before} shown earlier are not shown again{names_suffix}{end}"
        line = f"{total} entities match the filters{k_shown} — {tail}" if show_xx else tail
        return line + more
    tail = f"{new} new, {before} shown earlier{names_suffix}{end}"
    line = f"{total} match{k_shown} — {tail}" if show_xx else tail
    return line + more


def _format_search_report(
    queries: list[dict],
    summaries: list[str],
    per_query_warnings: list[list[str]],
) -> list[str]:
    """Per-query summary line followed by that query's warnings, grouped under a
    'Query:' header when there is more than one query (mirrors
    _format_warn_lines)."""
    lines: list[str] = []
    multi = len(queries) > 1
    for q, summ, ws in zip(queries, summaries, per_query_warnings):
        if multi:
            lines.append(f"Query: {_format_query_header(q)}")
            if summ:
                lines.append(f"  {summ}")
            lines.extend(f"  {_indent_continuation(w, '    ')}" for w in ws)
        else:
            if summ:
                lines.append(summ)
            lines.extend(_indent_continuation(w, "  ") for w in ws)
    return lines


# ============================================================================
# KNN Query
# ============================================================================

def _augment_kinds_with_theorem_collection(
    kinds: list[EntityKind], q: dict,
) -> list[EntityKind]:
    """Append THEOREM_COLLECTION when the agent asked for lemmas AND gave a semantic
    description (the ranked discovery path). exact_name and pure-pattern (no
    description) queries are excluded: a theorem collection IS pattern-filterable
    (the ML any-member-match gate), but without a description it cannot be semantically
    ranked (the gate only filters, it does not rank), so auto-adding it there would only
    add noise / crowd out the structural matches the agent asked for. To target a
    collection on those paths
    the agent passes ``kinds: ["named theorem bundles"]`` explicitly (the legacy
    ``"named theorems"`` label is still accepted)."""
    has_description = bool(q.get("description") or q.get("long_description"))
    if (not q.get("exact_name")
            and EntityKind.THEOREM in kinds and has_description
            and EntityKind.THEOREM_COLLECTION not in kinds):
        return kinds + [EntityKind.THEOREM_COLLECTION]
    return kinds


async def _run_knn_for_query(
    ml_state: Minilang_State, q: dict,
) -> _KnnQueryResult:
    """Parse a query dict and run semantic_knn. Reads ``k`` from the query dict."""
    exact_name = q.get("exact_name") or None
    # An exact_name lookup resolves the name in one namespace chosen by `kinds`,
    # with no cross-kind fallback. When the agent omits `kinds` it would default
    # to `constant` only, so a real theorem (e.g. `card_Un_le`) is reported
    # "Undefined". Default an exact_name lookup to constant+theorem instead;
    # other kinds (type/typeclass/locale) still require an explicit `kinds`. A
    # semantic query keeps the `constant` default (consistent with the filter
    # path in `_semantic_search_with_filtering`).
    default_kinds = ["constant", "theorem"] if exact_name else ["constant"]
    try:
        kinds = [_kind_of_label(label) for label in (q.get("kinds") or default_kinds)]
    except KeyError as e:
        return ([], [], f"Invalid entity kind: {e}", 0)
    kinds = _augment_kinds_with_theorem_collection(kinds, q)
    fetched, warnings, total = await ml_state.semantic_knn_counted(
        q.get("description") or q.get("long_description") or None, _query_k(q), kinds,
        term_patterns=q.get("term_patterns") or [],
        type_patterns=q.get("type_patterns") or [],
        theories_include=q.get("theories_include") or [],
        name_contains=q.get("name_contains") or [],
        exact_name=exact_name,
        target_type=q.get("target_type") or "")
    return (fetched, warnings, None, total)


async def _gather_knn(
    ml_state: Minilang_State, queries: list[dict],
) -> tuple[list[dict], list[_KnnQueryResult], list[str]]:
    passed, results, failures = await _gather_queries(
        [(q, _run_knn_for_query(ml_state, q)) for q in queries])
    if failures and not passed:
        raise _FailedQueries({"queries": queries}, "\n".join(failures))
    return passed, results, failures


# ============================================================================
# Search Strategies
# ============================================================================


async def _render_fetched_entities(
    session: Session,
    ml_state: Minilang_State,
    entities: list[RetrievedEntity],
    buf,
    *,
    indent: int = 0,
    force_names: 'frozenset[short_name] | set[short_name]' = frozenset(),
) -> list[str]:
    """Batch-fetch abbreviation definitions for ``entities`` and render each via
    the unified ``_format_fetched_entity`` renderer (statement, ``[manual]`` tag,
    declaring definition, abbreviation expansions) into ``buf``.

    Returns the compact ``name: expr`` summary lines (used for retrieval
    logging). Shared by the ``query`` tool (``_semantic_search_direct``) and the
    worker's "Useful lemmas" prompt block (``Session._render_useful_lemmas``) so
    both print looked-up theorems identically. The caller owns any surrounding
    warnings / ``[manual]`` footer / logging."""
    # Batch-fetch abbreviation definitions for unseen abbreviations
    unseen_abbrevs: list[str] = []
    for f in entities:
        for name in f.entity.abbreviation_names:
            if name not in session.seen_abbreviations and name not in unseen_abbrevs:
                unseen_abbrevs.append(name)
    abbrev_defs: dict = {}
    if unseen_abbrevs:
        defs = await ml_state.abbreviation_defs(unseen_abbrevs)
        for name, defn in zip(unseen_abbrevs, defs):
            if defn is not None:
                abbrev_defs[name] = defn
    # Format with unified renderer
    retrieved: list[str] = []
    for f in entities:
        await _format_fetched_entity(f, buf, indent=indent, session=session,
                                     ml_state=ml_state,
                                     def_info=not getattr(f, 'suppress_def', False),
                                     potential_defs=(f.score == 1.0),
                                     abbreviation_defs=abbrev_defs,
                                     force_definition=(f.entity.short_name in force_names))
        expr_str = _trunc_expr(', '.join(e.unicode for e in f.entity.expression))
        retrieved.append(f"{f.entity.short_name.unicode}: {expr_str}")
    return retrieved


async def _semantic_search_direct(
    session: Session, queries: list[dict],
    override_state: Minilang_State | None = None,
) -> str:
    """Run semantic search queries concurrently, returning formatted results.
    Each query carries its own ``k`` (see ``_query_k``)."""
    ml_state = override_state or session.retrieval_state()

    queries, knn_results, failures = await _gather_knn(ml_state, queries)

    seen = session.seen_entities
    seen_before = set(seen)
    per_query_warnings = _collect_query_warnings(knn_results)
    for q, qwarns in zip(queries, per_query_warnings):
        overflow = _number_overflow_warning(q)
        if overflow:
            qwarns.append(overflow)
    # Collect new entities, tracking per-query (new / shown-before) counts for
    # the summary lines.  exact_name queries bypass the seen_entities dedup so
    # the agent always gets the full entity info on an explicit lookup.
    queued: dict[short_name, RetrievedEntity] = {}
    force_names: set[short_name] = set()
    any_found = False
    summary_lines: list[str] = []
    for q, (fetched, _warnings, _error, total) in zip(queries, knn_results):
        k = _query_k(q)
        is_exact = bool(q.get("exact_name"))
        new = 0
        before_names: list[short_name] = []
        # Names this query has already counted. A repeat of the same name within
        # ONE query's fetched list (e.g. a bundle whose members share one stored
        # record, so all render under one name) is one shown line, so it must be
        # one count: `new` reports the deduplicated lines, not the raw records.
        counted: set[short_name] = set()
        # An exact_name lookup of a multi-theorem fact (bundle) is already capped
        # at EXACT_NAME_BUNDLE_LIMIT members by key_of_theorems; show them all
        # rather than re-truncating to the semantic-query default k.
        for f in (fetched if is_exact else fetched[:k]):
            sn = f.entity.short_name
            if sn in counted:
                continue
            counted.add(sn)
            any_found = True
            if not is_exact and sn in seen_before:
                before_names.append(sn)
                continue
            new += 1
            seen.add(sn)
            if is_exact and sn not in force_names:
                # Upgrade a semantic hit in place, keeping its first position.
                queued[sn] = f
                force_names.add(sn)
            else:
                queued.setdefault(sn, f)
        verbose = (session.search_summary_count + len(summary_lines)) < 15
        summary_lines.append(_format_search_summary(q, total, k, new, before_names, verbose))

    if not queued:
        totals = [r[3] for r in knn_results]
        if not any_found and not any(totals):
            no_new_lines: list[str] = ["No relevant entities found."]
            no_new_lines.extend(_format_warn_lines(queries, per_query_warnings))
        else:
            no_new_lines = _format_search_report(queries, summary_lines, per_query_warnings)
            session.search_summary_count += len(summary_lines)
        result = "\n".join(no_new_lines + failures)
        session.log_tool_response(session.tool_name(TOOL_SEARCH), result)
        return result

    # Format with unified renderer
    buf = StringIO()
    new_items = list(queued.values())
    retrieved = await _render_fetched_entities(session, ml_state, new_items, buf,
                                               force_names=force_names)
    for line in _format_search_report(queries, summary_lines, per_query_warnings) + failures:
        buf.write(line)
        buf.write('\n')
    session.search_summary_count += len(summary_lines)
    if not session.seen_manual_note and any(
            f.entity.kind in _THEOREM_KINDS and not getattr(f.entity, 'roles', [])
            for f in new_items):
        buf.write("\n" + MANUAL_LEMMA_NOTE + "\n")
        session.seen_manual_note = True
    if retrieved:
        query_str = "; ".join(_format_query_header(q) for q in queries)
        session.log_retrieval(query_str, retrieved, quiet=True)
    result = buf.getvalue().rstrip('\n')
    session.log_tool_response(session.tool_name(TOOL_SEARCH), result)
    return result


class Interaction_RetrieveForSearch(Interaction_Retrieve):
    """Retrieve entities for semantic search filtering. No prove-in-time."""

    async def prompt(self, indent: int, file: MyIO) -> None:
        title = self._entity_title()
        print_indent(indent, file)
        if self.query:
            file.write(f"You are looking for {title} establishing:")
            print_paragraph(indent, file, self.query)
        else:
            file.write(f"You are looking for {title} matching the search criteria.")
        file.write("\n")
        file.write(f"Select all relevant {title} from the following list:\n")
        await self._prompt_candidates(indent, file)
        if self.fork_allowed_tools is None or TOOL_SEARCH in self.fork_allowed_tools:
            file.write(f"\nYou are encouraged to call the `{tn(TOOL_SEARCH)}` tool "
                       "to find more if none of the above is relevant.\n")
        file.write("Answer with the indices of all relevant entries.\n")


async def _semantic_search_with_filtering(
    session: Session, queries: list[dict],
    override_state: Minilang_State | None = None,
) -> str:
    """Run semantic search and spawn one sub-agent per query to filter candidates.

    Sub-agents run concurrently via ``asyncio.gather``. Each sub-agent returns
    the list of entities it selected; the parent formats them into the final
    search result string.

    ``exact_name`` queries are NOT fork-filtered (there is nothing to choose once
    the name is known): they are routed through the direct path
    (``_semantic_search_direct``, as in NO mode), which honours ``exact_name`` and
    surfaces its warnings (e.g. ``Undefined: "<name>"``). Only the remaining
    queries get the fork-filtering treatment.
    """
    ml_state = override_state or session.retrieval_state()
    exact_queries = [q for q in queries if q.get("exact_name")]
    filter_queries = [q for q in queries if not q.get("exact_name")]
    sections: list[str] = []
    failures: list[str] = []
    if exact_queries:
        try:
            sections.append(await _semantic_search_direct(session, exact_queries, override_state))
        except _FailedQueries as e:
            failures.append(e.reason)

    interactions: list[tuple[dict, Interaction_RetrieveForSearch]] = []
    for q in filter_queries:
        try:
            kinds = [_kind_of_label(label) for label in (q.get("kinds") or ["constant"])]
        except KeyError:
            continue
        kinds = _augment_kinds_with_theorem_collection(kinds, q)
        interaction = Interaction_RetrieveForSearch(
            state=ml_state, query=q.get("description") or q.get("long_description") or "", kinds=kinds,
            initial_k=50,
            single_choice=False,
            term_patterns=q.get("term_patterns") or [],
            type_patterns=q.get("type_patterns") or [],
            theories_include=q.get("theories_include") or [],
            name_contains=q.get("name_contains") or [],
            target_type=q.get("target_type") or "",
        )
        interactions.append((q, interaction))

    if not interactions:
        return (_join_query_results(sections, failures) if exact_queries
                else "No relevant entities found.")

    async def select(
        inter: Interaction_RetrieveForSearch,
    ) -> tuple[list[IsabelleEntity], dict[str, RetrievedEntity]]:
        selected = await session.launch_interaction(inter)
        candidates = await inter.candidate_facts()
        return selected, {f.entity.full_name: f for f in candidates}

    passed, results, errors = await _gather_queries(
        [(q, select(inter)) for q, inter in interactions])
    failures.extend(errors)
    if not results:
        return _join_query_results(sections, failures)

    _empty_msg = ("No relevant entities exist. "
        "Exhaustive search completed — you MUST consider alternative proof strategies."
        if session.interactive_retrieval == InteractiveRetrievalMode.YES_WITH_RECURSIVE_RETRIEVAL
        else "No relevant entities found.")

    seen = session.seen_entities

    buf = StringIO()
    multi = len(interactions) > 1

    for q, (selected, fmap) in zip(passed, results):
        if multi:
            buf.write(f"Query: {_format_query_header(q)}\n")
        indent = 1 if multi else 0

        new_fetched: list[RetrievedEntity] = []
        repeated_names: 'list[short_name]' = []
        for entity in selected:
            if entity.short_name in seen:
                repeated_names.append(entity.short_name)
            else:
                f = fmap.get(entity.full_name)
                if f is not None:
                    new_fetched.append(f)
                seen.add(entity.short_name)

        if not new_fetched and not repeated_names:
            print_indent(indent, buf)
            buf.write(f"{_empty_msg}\n")
        else:
            # Batch-fetch abbreviation definitions for unseen abbreviations
            unseen_abbrevs: list[str] = []
            for f in new_fetched:
                for name in f.entity.abbreviation_names:
                    if name not in session.seen_abbreviations and name not in unseen_abbrevs:
                        unseen_abbrevs.append(name)
            abbrev_defs: dict = {}
            if unseen_abbrevs:
                defs = await ml_state.abbreviation_defs(unseen_abbrevs)
                for name, defn in zip(unseen_abbrevs, defs):
                    if defn is not None:
                        abbrev_defs[name] = defn

            for f in new_fetched:
                await _format_fetched_entity(f, buf, indent=indent,
                                             session=session, ml_state=ml_state,
                                             def_info=True,
                                             potential_defs=(f.score == 1.0),
                                             abbreviation_defs=abbrev_defs)

        _format_repeated(
            [f.entity.short_name for f in new_fetched],
            repeated_names, buf, indent=indent)
        if multi:
            buf.write("\n")

    sections.append(buf.getvalue().rstrip('\n') or _empty_msg)
    return _join_query_results(sections, failures)


async def _semantic_search_extend_candidates(
    session: Session, queries: list[dict], interaction: Interaction_Retrieve,
    override_state: Minilang_State | None = None,
) -> str:
    """Run semantic search queries and extend the active interaction's candidate list.
    Output uses the same format as the interaction prompt, with continuing indices."""
    ml_state = override_state or session.retrieval_state()

    queries, knn_results, failures = await _gather_knn(ml_state, queries)

    per_query_warnings = _collect_query_warnings(knn_results)

    # Deduplicate against existing candidates and across queries
    existing = await interaction.candidate_facts()
    existing_names = {f.entity.full_name for f in existing}
    new_facts: list[RetrievedEntity] = []
    seen_new: set[str] = set()
    for fetched_list, _warnings, _error, _total in knn_results:
        for f in fetched_list:
            name = f.entity.full_name
            if name in existing_names or name in seen_new:
                continue
            seen_new.add(name)
            new_facts.append(f)

    if not new_facts:
        lines: list[str] = ["No new matching entities found."]
        lines.extend(_format_warn_lines(queries, per_query_warnings))
        return "\n".join(lines + failures)

    # Extend the interaction's candidate list
    start_idx = len(existing)
    existing.extend(new_facts)

    # Format with unified renderer (numbered for fork prompt)
    buf = StringIO()
    for i, fetched in enumerate(new_facts):
        await _format_fetched_entity(fetched, buf, prefix=f"{start_idx + i}. ",
                                     ml_state=ml_state)
    for w in _format_warn_lines(queries, per_query_warnings) + failures:
        buf.write(w)
        buf.write('\n')
    return buf.getvalue().rstrip('\n')


# ============================================================================
# Tool Entry Points
# ============================================================================

async def _query_entity_core(connection, tag: EntityKind, name: str,
    ctxt: Any = None,
    ) -> tuple[str, bool, 'universal_key | None']:
    """Core query logic: resolve name, look up semantic record, format.
    Returns (formatted_text, is_error, uk_or_None). Needs only a connection, no Session.
    uk is returned for callers that need to fetch definition sources."""
    # The two-value form in BOTH branches: the qualified live name was being
    # computed and thrown away here (DYNAMIC_MEMBER_NAMING_PLAN.md §2.1's
    # second site).  It is applied through apply_live_name_if_member below --
    # never a blind substitution: rec.name is fully qualified while the
    # caller's may not be, and an index-free live name (a single-member
    # collection resolved from the bare `C`) must keep the stored name.
    try:
        uk, live_name = await universal_key_and_name_of(connection, tag, name, ctxt=ctxt)
        prefix = ""
    except UndefinedEntity:
        if "." in name:
            short = name.rsplit(".", 1)[1]
            try:
                uk, live_name = await universal_key_and_name_of(connection, tag, short, ctxt=ctxt)
                prefix = f"The {name} is undefined, but we find:\n"
            except (IsabelleInterrupt, ConnectionError, EOFError, SessionQuit):
                raise
            except Exception:
                return (f'Undefined: "{name}". Try query.', True, None)
        else:
            return (f'Undefined: "{name}". Try query.', True, None)
    except IsabelleInterrupt:
        raise
    except IsabelleError as e:
        return (str(e), True, None)

    # The record's name and expression are re-rendered against the live query
    # context (ruled 2026-08-23); only the English interpretation is the stored
    # string.  `live_name` is fully qualified, so it interns to itself — the
    # direct branch and the short-name retry normalize here.
    try:
        live_info, _ = (await retrieve_entities_with_diagnostics(
            connection, ctxt, [(tag, live_name)]))[0]
    except IsabelleInterrupt:
        raise
    except IsabelleError as e:
        return (str(e), True, None)
    if live_info is not None and live_info[0].unicode.startswith("??."):
        # No spelling resolves to this entity here (extern's last fallback
        # already tried the fully qualified name).  Ruled 2026-08-24: suppress —
        # the same delete-don't-display policy as the search listing's drop;
        # nothing of the entity is shown, not even the stored record.
        return (f'"{name}" is not accessible in the current proof context.',
                True, None)
    rec = await retrieval_closure(connection).record(uk, live_name)
    buf = StringIO()
    buf.write(prefix)
    kind_label = rec.kind.label if rec is not None else tag.label
    if live_info is not None:
        # The live name wins here, unconsulted by §2.1's member-name guard
        # (ruled 2026-08-24): name and expression come from the same live
        # enumeration, so citing the shown name reproduces the shown content —
        # the mismatch that guard exists to prevent cannot arise.  The kinds
        # with no live expression renderer keep the stored expression (ruled
        # 2026-08-24: exactly these three); a live empty list on any other
        # kind is the honest current state and shows as empty.
        heading_name = live_info[0].unicode
        exprs = (None if tag in (EntityKind.TYPE, EntityKind.CLASS, EntityKind.LOCALE)
                 else live_info[1])
    else:
        # No live rendering (a kind without a retrieve branch): stored
        # rendering, still under §2.1's guarded member-name substitution.
        if rec is not None:
            rec = apply_live_name_if_member(rec, live_name)
        heading_name = rec.name if rec is not None else name
        exprs = None
    _format_record(buf, f"{kind_label} {heading_name}", rec, exprs=exprs)

    return (buf.getvalue().rstrip('\n'), False, uk)


def _format_record(buf, heading: str, rec, exprs: 'list | None' = None) -> None:
    """Write one entity-semantics block: ``{heading}:`` plus an expression and
    the record's interpretation. ``heading`` must already contain the entity
    name (a ``{kind.label} {name}`` pair, or an abbreviation heading like
    ``Abbreviation constant …`` / ``Raw constant …``). ``exprs`` is the
    live-rendered expression list, shown via ``print_expression_list`` — the
    same renderer as search listings, so truncation lives in one place;
    ``None`` falls back to the record's stored expression (the kinds with no
    live renderer, and the no-live-info path). With neither a record nor
    ``exprs`` there is nothing to write beyond the heading."""
    if exprs is not None:
        buf.write(f"{heading}:")
        print_expression_list(2, buf, exprs)
    elif rec is not None:
        buf.write(f"{heading}:")
        print_paragraph(2, buf, trunc_expr(rec.expr) if rec.expr else "")
    else:
        buf.write(f"{heading}\n")
        return
    if rec is not None and rec.interpretation:
        buf.write(rec.interpretation)
        buf.write('\n')


async def _handle_exact_term_query(
    session: Session, term_str: str,
    override_state: Minilang_State | None = None,
) -> str:
    """Handle an exact_term query: parse, show unfolded form, get head semantics."""
    ml_state = override_state or session.retrieval_state()
    try:
        head_name, raw_display, normal_display, abbrev_head = await ml_state.unfold_syntax(term_str)
    except InternalError_UnparsedTerm as e:
        return _escape_yxml(f"Failed to parse term: {pretty_unicode(e.reason)}")
    except IsabelleInterrupt:
        raise
    except IsabelleError as e:
        return _escape_yxml(f"Error: {'; '.join(pretty_unicode(err) for err in e.errors)}")

    buf = StringIO()
    buf.write(f"{normal_display} ≡ {raw_display}\n")

    # Abbreviation check first, NOT nested under `if head_name:` — for a bare
    # operator section like `(≠)` the expansion is a lambda (head_name == "")
    # while abbrev_head still names the abbreviation constant.
    rendered_head = False
    if abbrev_head and abbrev_head != head_name:
        try:
            uk = await universal_key_of(
                ml_state.connection, EntityKind.CONSTANT, abbrev_head, ctxt=ml_state.name)
            layered = await ml_state.constant_semantics_layers(uk, abbrev_head)
        except IsabelleInterrupt:
            raise
        except (UndefinedEntity, IsabelleError):
            layered = None
        if layered is not None:
            heading, rec = layered
            buf.write("Head ")
            _format_record(buf, heading, rec)
            rendered_head = True
    if not rendered_head and head_name:
        text, is_error, _uk = await _query_entity_core(
            ml_state.connection, EntityKind.CONSTANT, head_name, ctxt=ml_state.name)
        if not is_error:
            buf.write(f"Head {text}\n")
        else:
            buf.write(f"Head {head_name}\n")

    result = buf.getvalue().rstrip('\n')
    session.log_tool_response(session.tool_name(TOOL_SEARCH), result)
    return result


def _normalize_array_field(args: dict, field: str) -> dict:
    """Normalize a field that should be a list of dicts, handling common LLM malformations.

    Handles: JSON-encoded strings, single dict not wrapped in a list,
    and individual list items that are JSON strings instead of dicts.
    Raises ArgumentError on unrecoverable malformation.
    Returns a shallow copy of args with the field normalized.
    """
    value = args.get(field)
    if value is None:
        raise ArgumentError(args, f"Missing required field: {field}")

    if isinstance(value, str):
        try:
            value = json.loads(value)
        except (json.JSONDecodeError, ValueError):
            raise ArgumentError(args, f"'{field}' must be a JSON array, got an unparseable string")

    if isinstance(value, dict):
        value = [value]

    if not isinstance(value, list):
        raise ArgumentError(args, f"'{field}' must be an array, got {type(value).__name__}")

    normalized: list[dict] = []
    for i, item in enumerate(value):
        if isinstance(item, str):
            try:
                item = json.loads(item)
            except (json.JSONDecodeError, ValueError):
                raise ArgumentError(args, f"'{field}[{i}]' must be an object, got an unparseable string")
        if not isinstance(item, dict):
            raise ArgumentError(args, f"'{field}[{i}]' must be an object, got {type(item).__name__}")
        normalized.append(item)

    if not normalized:
        raise ArgumentError(args, f"'{field}' must be a non-empty array")

    return {**args, field: normalized}


# Per-query fields that the tool schema declares as arrays of strings. The ML
# entity-enumeration callbacks unpack these with `unpackList unpackString`
# (contrib/Isabelle_RPC/Tools/context.ML), so a scalar value sent by the LLM
# (e.g. name_contains="iff" instead of ["iff"]) makes the msgpack arg fail to
# unpack -> "Failed to unpack callback argument". Normalize before dispatch.
_QUERY_STRING_LIST_FIELDS = (
    "kinds", "term_patterns", "type_patterns", "theories_include", "name_contains",
)


def _normalize_query_string_list_fields(q: dict) -> dict:
    """Coerce the array-of-string query fields into actual lists of strings.

    Tolerates the common LLM malformation of passing a bare scalar (or a
    JSON-encoded array string) where the schema requires an array — mirroring
    ``_normalize_array_field``'s single-value-to-list handling. ``None`` /
    missing are left untouched (callers already default them via ``or []``).
    Returns a shallow copy with the affected fields normalized."""
    out = dict(q)
    for field in _QUERY_STRING_LIST_FIELDS:
        if field not in out:
            continue
        value = out[field]
        if value is None or isinstance(value, list):
            continue
        if isinstance(value, str):
            try:
                parsed = json.loads(value)
            except (json.JSONDecodeError, ValueError):
                parsed = None
            out[field] = parsed if isinstance(parsed, list) else [value]
        else:
            # Any other scalar (int/bool/…): wrap so packing as a list succeeds.
            out[field] = [value]
    return out


def _check_query_yxml(q: dict, index: int) -> None:
    """Reject a whole query before stripping empty patterns changes their indices."""
    for field, value in q.items():
        for i, item in enumerate(value if isinstance(value, list) else [value]):
            if isinstance(item, str) and (match := re.search(r"[\x05\x06]", item)):
                suffix = f"[{i}]" if isinstance(value, list) else ""
                path = _escape_yxml(f"queries[{index}].{field}{suffix}")
                raise ArgumentError(q, f"{path}: {match.group()!r}")


def _parenthesize_query_term_strings(q: dict) -> dict:
    """Wrap the query's ``exact_term`` field in parentheses so a bare operator
    parses.

    A pattern like ``≤`` / ``<`` / ``*`` is not a parseable term on its own,
    but Isabelle reads the parenthesized operator section ``(≤)`` as the
    underlying constant. For any already-valid term ``t``, ``(t)`` parses to
    the identical term, so wrapping is a no-op for normal patterns.

    ``term_patterns`` are NOT wrapped here — the ML-side ``parse_patterns``
    handles the parenthesized-fallback per-pattern (retrying with parens only
    when the bare parse fails), which avoids breaking terms like ``CARD`` that
    have special syntax incompatible with outer parens.

    Only ``exact_term`` is parenthesized; ``term_patterns`` are merely
    whitespace-stripped (empties dropped).  ``type_patterns`` / ``target_type``
    are *types*, and name/description/theory fields are never parsed as terms."""
    out = dict(q)
    tps = out.get("term_patterns")
    if isinstance(tps, list):
        out["term_patterns"] = [
            p.strip() for p in tps if isinstance(p, str) and p.strip()]
    et = out.get("exact_term")
    if isinstance(et, str) and et.strip():
        out["exact_term"] = f"({et.strip()})"
    return out


async def _query_tool_logic(session: Session, args: dict) -> tuple[str, bool]:
    session.log_tool_call(session.tool_name(TOOL_SEARCH), args)
    try:
        if BATCHED_SEMANTIC_SEARCH:
            args = _normalize_array_field(args, "queries")
            queries = args["queries"]
        else:
            queries = [args]

        # Resolve optional context_at override
        context_at_id = (args.get("context_at") or "").strip() or None
        override_state: Minilang_State | None = None
        if context_at_id is not None:
            try:
                override_state = session.resolve_context_at(context_at_id)
            except ValueError as e:
                error_msg = str(e)
                session.log_tool_response(session.tool_name(TOOL_SEARCH), f"ERROR: {error_msg}")
                return (error_msg, True)

        # Coerce array-of-string fields the LLM may have sent as scalars, so
        # they survive the ML callbacks' `unpackList unpackString` arg schema.
        failures: list[str] = []
        valid: list[dict] = []
        for index, raw in enumerate(queries):
            q = _normalize_query_string_list_fields(raw)
            try:
                _check_query_yxml(q, index)
            except ArgumentError as e:
                failures.append(f"Warning: {e.reason}")
            else:
                valid.append(q)
        # Parenthesize `exact_term` so a bare operator like `≤` parses: Isabelle
        # reads `(≤)` as the operator constant, and `(t)` == `t` for any
        # already-valid term, so this is a no-op for normal terms. `term_patterns`
        # get their parenthesized fallback ML-side instead.
        queries = [_parenthesize_query_term_strings(q) for q in valid]

        # Separate exact_term queries from regular queries
        exact_term_queries = [q for q in queries if q.get("exact_term")]
        regular_queries = [q for q in queries if not q.get("exact_term")]

        results: list[str] = []

        # Handle exact_term queries
        for q in exact_term_queries:
            outcome = await _run_query(q, _handle_exact_term_query(
                session, q["exact_term"], override_state))
            if isinstance(outcome, _FailedQueries):
                failures.append(outcome.reason)
            else:
                results.append(outcome)

        # Handle regular queries
        if regular_queries:
            pending = session.fork_pending
            if (pending is not None and not pending.answer.done()
                    and isinstance(pending.interaction, Interaction_Retrieve)):
                # Fork session extending its own candidate list
                search = _semantic_search_extend_candidates(
                    session, regular_queries, pending.interaction, override_state)
            elif session.interactive_retrieval == InteractiveRetrievalMode.NO:
                search = _semantic_search_direct(session, regular_queries, override_state)
            else:
                search = _semantic_search_with_filtering(session, regular_queries, override_state)
            try:
                results.append(await search)
            except _FailedQueries as e:
                failures.append(e.reason)

        return (_join_query_results(results, failures), False)
    except ArgumentError as e:
        error_msg = _escape_yxml(str(e))
        session.log_tool_response(session.tool_name(TOOL_SEARCH), f"ERROR: {error_msg}")
        return (error_msg, True)
    except IsabelleInterrupt as e:
        raise asyncio.CancelledError("Isabelle interrupted: " + "; ".join(e.errors)) from e
    except IsabelleError as e:
        error_msg = _escape_yxml('; '.join(pretty_unicode(err) for err in e.errors))
        session.log_tool_response(session.tool_name(TOOL_SEARCH), f"ERROR: {error_msg}")
        return (error_msg, True)
    except SessionQuit as e:
        # An interactive-retrieval fork launched from inside this tool call
        # stopped without answering. This is a work boundary (the `query` tool):
        # offer the reason back to state on THIS session -- which may itself
        # be a fork, in which case the setter settles its own slot in turn --
        # and end the call. settle_quit may refuse the write (a standing
        # terminal verdict, or a pending DeepRestart, takes precedence). Must
        # stay ABOVE `except Exception`, whose first act is `sys.exit(1)`
        # under AoA_Debug.
        session.settle_quit(e.quit_info)
        session.log_tool_response(session.tool_name(TOOL_SEARCH),
                                  f"{e.quit_info.reason}: {e}")
        return (str(e), True)
    except (ConnectionError, EOFError):
        raise asyncio.CancelledError("connection lost")
    except Exception as e:
        msg = f"UNEXPECTED ERROR: {type(e).__name__}: {e}"
        session.log_tool_response(session.tool_name(TOOL_SEARCH), msg)
        if session.runtime.debug:
            sys.exit(1)          # declare [[AoA_Debug]]: surface latent bugs loudly
        # Otherwise give up cleanly rather than killing the host. Raising is NOT an
        # option: this runs behind the MCP HTTP boundary, so an exception here
        # becomes an HTTP/MCP error to the SDK client and never reaches the
        # IsaMini.AoA RPC caller -- which is exactly why sys.exit was used. The
        # quit_info rail is the mechanism that does cross: check_budget() reads
        # quit_info.is_terminal at the top of ToolExecutor.execute and stops the
        # follow-up call the model may already be emitting. Same treatment as
        # LMUnreachable in mcp_http_server.
        session.settle_quit(TechnicalFailure(detail=msg))
        return (msg, True)
