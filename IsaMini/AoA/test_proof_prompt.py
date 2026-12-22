"""Offline checks for the proof guidance shared by the main agent and workers."""
from unittest.mock import Mock

import pytest

from IsaMini.AoA import config
from IsaMini.AoA.mcp_http_server import _tool_schemas_for
from IsaMini.AoA.model import Role_Major, Role_Worker, Session
from IsaMini.AoA.task import LearningTask

pytestmark = pytest.mark.asyncio

CONSTRUCTION = """Proof construction
- In each edit, provide as much of the proof tree as you can confidently formalize, including nested subproofs.
- Submit multiple independent edits in the same response whenever possible.
- Leave holes only when you need feedback from the proof system or further mathematical reasoning."""
DELEGATION = """Delegation
- Delegate a subproblem when solving it would substantially distract you from your main line of reasoning."""


@pytest.mark.parametrize("worker", [False, True])
@pytest.mark.parametrize("has_system", [False, True])
async def test_shared_guidance(worker, has_system):
    role = Role_Worker(target=Mock()) if worker else Role_Major()
    session = Session(parent=Session() if worker else None, role=role)
    system = await session.system_prompt() if has_system else ""
    initial = await session.task.initial_prompt(role, session, has_system)
    assert system is not None
    text = system + initial
    assert text.count(CONSTRUCTION + "\n\n" + DELEGATION) == 1
    assert ("Proof construction" in initial) == (not has_system)
    for obsolete in ("formalize a *plan*", "plan a proof", "breadth-first", "one layer at a time",
                     "on each non-trivial", "Holes are expected", "would derail"):
        assert obsolete not in text
    if has_system:
        assert "- subagent:" in system and "- cancel_subagent:" in system


async def test_worker_at_depth_limit():
    role = Role_Worker(target=Mock())
    session = Session(parent=Session(), role=role)
    session.SUBAGENT_NESTING_DEPTH = 1
    assert "request" in _tool_schemas_for(session)
    system = await session.system_prompt()
    assert system is not None
    initial = await session.task.initial_prompt(role, session, has_system=False)
    for text in (system, initial):
        assert CONSTRUCTION in text
        assert "Delegation" not in text and "subagent" not in text


@pytest.mark.parametrize("depth", [0, 3])
async def test_major_dispatch_surface(depth):
    session = Session()
    session.SUBAGENT_NESTING_DEPTH = depth
    system = await session.system_prompt()
    assert system is not None
    assert CONSTRUCTION in system
    for name in ("request", "subagent", "cancel_subagent"):
        assert (name in _tool_schemas_for(session)) == bool(depth)
        assert (f"- {name}:" in system) == bool(depth)
    for text in ("Delegation", "sub-agent", "by you or your sub-agents"):
        assert (text in system) == bool(depth)
    for name in ("answer_refutation", "answer_constraint_request"):
        assert (name in _tool_schemas_for(session)) == bool(depth)


@pytest.mark.parametrize("enabled", [False, True])
async def test_role_and_gate_guidance(enabled, monkeypatch):
    monkeypatch.setattr(config, "DISABLE_REQUEST_GENERAL_LEMMAS", not enabled)
    major = Session()
    major.task = LearningTask("by simp")
    major.enable_read_memory = major.enable_write_memory = enabled
    worker = Session(parent=major, role=Role_Worker(target=Mock()))
    major.gate_global_lemma_proofs = worker.gate_global_lemma_proofs = enabled
    main = await major.system_prompt()
    sub = await worker.system_prompt()
    assert main is not None and sub is not None
    for text in (main, sub):
        assert ('kinds: ["experience"]' in text) == enabled
        assert ("- write_memory:" in text) == enabled
    assert "original Isar proof" in main.split("\n\n")[0] and "original Isar proof" not in sub
    assert "`query` for it first" in main and "Search for them with `query` first" in sub
    assert ("under `global`, then dispatch a sub-agent" in main) == enabled
    assert ("prove it as a `Have` under `global`" in main) != enabled
    assert "under `global`" not in sub and "handed a specific goal" in sub
    assert ("raise a `request`" in sub) == enabled
    assert ("prove the specific instance" in sub) != enabled
