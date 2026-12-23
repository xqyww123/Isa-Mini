"""Offline checks for the proof guidance shared by the main agent and workers."""
from unittest.mock import AsyncMock, Mock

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
    if worker:
        session._render_useful_lemmas = AsyncMock(return_value="")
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
    session._render_useful_lemmas = AsyncMock(return_value="")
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
    assert "under `global`" not in sub and "handed a specific goal" not in sub
    assert "- recall: Recall the proof state. Use only when you have lost track." in sub
    assert ("raise a `request`" in sub) == enabled
    assert ("prove the specific instance" in sub) != enabled


@pytest.mark.parametrize("has_system", [True, False])
async def test_worker_opening_inlines_scoped_yaml_and_rebuilds_after_reset(tmp_path, has_system):
    from unittest.mock import AsyncMock, patch

    from IsaMini.AoA import model as m
    from IsaMini.AoA.driver_api import APIDriver, UserMsg
    from IsaMini.AoA.test_delegatable_target import child, have, tree

    with patch("tempfile.mkdtemp", return_value=str(tmp_path)):
        main, first = tree(lambda: APIDriver(provider=Mock()), num_goals=2)
    assert isinstance(main, APIDriver)
    sibling = child(main.root, m.GoalNode, False, True)
    child(sibling, m.Intro, "")
    target = have(first)
    role = Role_Worker(target=target, suggestions="Try induction.", useful_lemmas=["L"])
    worker = APIDriver(parent=main, provider=Mock(), role=role)
    if not has_system:
        worker.system_prompt = AsyncMock(return_value=None)
    lemmas = AsyncMock(return_value="Useful lemmas:\n  - L: P")
    worker._render_useful_lemmas = lemmas

    def current():
        worker.refresh_YAML()
        return (tmp_path / "proof.yaml").read_text(encoding="utf-8").rstrip("\n")

    scope = current()
    assert "target step `1`" in scope
    async def opening():
        message = (await worker._initial_messages())[-1]
        assert isinstance(message, UserMsg)
        return message.content

    logged = await worker.initial_prompt()
    sent = await opening()
    assert logged == sent
    lemmas.assert_awaited_once()
    assert sent.startswith("Prove the lemma `h`: P\n\n" + scope + "\n\nSuggestions:\nTry induction.")
    assert sent.count(scope) == sent.count("Useful lemmas:\n  - L: P") == 1
    assert "goal2" not in sent and "proof.yaml" not in sent
    for _ in range(22):
        child(target, m.Intro, "")
    worker._reset_view_state()
    updated = current()
    assert updated.count("\n") > 20 and "target step `23`" in updated
    rebuilt = await opening()
    assert updated in rebuilt and scope not in rebuilt
    assert "proof.yaml" not in rebuilt


async def test_codex_cli_instructions_keep_recall_without_forcing_it():
    from pathlib import Path

    from IsaMini.AoA.driver_codex import Codex_Driver
    from IsaMini.AoA.test_codex_fork import codex_major

    with codex_major() as main:
        worker = Codex_Driver(parent=main, role=Role_Worker(target=Mock()))
        for driver in (main, worker):
            driver._write_model_instructions(await driver.system_prompt())
            assert driver._model_instructions_path is not None
            text = Path(driver._model_instructions_path).read_text(encoding="utf-8")
            assert "- mcp__proof__recall: Recall the proof state. Use only when you have lost track." in text
            assert "proof.yaml" not in text


async def test_main_opening_is_the_current_proof_including_all_goals(tmp_path):
    from unittest.mock import patch
    from IsaMini.AoA import model as m
    from IsaMini.AoA.driver_api import APIDriver, UserMsg
    from IsaMini.AoA.test_delegatable_target import child, tree

    with patch("tempfile.mkdtemp", return_value=str(tmp_path)):
        main, first = tree(lambda: APIDriver(provider=Mock()), num_goals=2)
    assert isinstance(main, APIDriver)
    child(main.root, m.GoalNode, False, True)
    for step in ("goal1.1", "goal1.2"):
        main.refresh_YAML()
        scope = (tmp_path / "proof.yaml").read_text(encoding="utf-8").rstrip("\n")
        assert step in scope and "goal2.1" in scope
        assert (await main._initial_messages())[-1] == UserMsg(
            "Complete the following proof using the proof tools.\n\n" + scope)
        child(first, m.Intro, "")
        main._reset_view_state()
    assert "proof.yaml" not in str(await main.system_prompt())
    assert "proof.yaml" not in str(_tool_schemas_for(main))
    assert "proof.yaml" not in main.retry_prompt({first})


async def test_recall_file_error_stays_internal(tmp_path):
    from IsaMini.AoA.mcp_http_server import ToolExecutor
    from IsaMini.AoA.test_api_tool_budget import driver

    session = await driver(100)
    session.YAML_path = str(tmp_path / "proof.yaml")
    session.refresh_YAML = Mock(side_effect=PermissionError(13, "Permission denied", session.YAML_path))
    assert await ToolExecutor(session).execute("recall", {}) == ("Proof state unavailable", True)
    assert getattr(session.quit_info, "detail", None) == "Proof state unavailable"
