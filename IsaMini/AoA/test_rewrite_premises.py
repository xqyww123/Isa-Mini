"""Rewrite preflight, without an Isabelle process: errors and retries, and where the
targets chosen for a looping rule land."""
import asyncio
import io
from types import SimpleNamespace
from unittest.mock import AsyncMock, Mock, call

import pytest

from IsaMini.AoA import model as m
from IsaMini.AoA import worker_lemmas
from IsaMini.AoA.test_user_operations import bare_session

WRAP_RULE: m.FactByName = {"name": "wrap"}
WRAP = m.IsabelleFact_Presented("Test.wrap", m.IsaTerm.from_agent("wrap"), WRAP_RULE, [])


def rewrite(*replies, using: list[tuple[m.Fact, m.IsabelleFact]] = [(WRAP_RULE, WRAP)]):
    session = bare_session()
    session.launch_interaction = AsyncMock(side_effect=AssertionError("unexpected interaction"))
    callback = AsyncMock(side_effect=replies)
    state = m.Minilang_State(Mock(callback=callback), "$init")
    state.fetch_facts = AsyncMock(return_value=[fact for _, fact in using])
    state.validate_prove_in_time = AsyncMock(return_value=[None])
    op = m.Rewrite.gen_single({
        "using": [raw for raw, _ in using], "use system simplifiers": False,
        "rewrite goal": False, "rewrite premises": ["h(4)"]})
    node = op.factory(m.NodeConfig("1", state, None))
    node._execute_opr = AsyncMock()
    node._refresh_all_after_me = AsyncMock()
    node._delete_me = Mock(return_value=SimpleNamespace(parent=None, _refresh_me_alone=AsyncMock()))
    result = m.Minilang_State(state.connection, "$1")
    result.messages = [m.Intro_Bindings_Msg(([], []), ([], []), ([], []))]
    node.resulting_state = Mock(return_value=result)
    return op, node, callback, session


@pytest.mark.parametrize("count", [1, 2])
def test_invalid_index_is_an_edit_failure_and_retry_checks_again(count):
    op, node, callback, session = rewrite(m.IsabelleError(["bad ", "h(4)"], None), [])
    session.age += 1
    outcome = m.EditOutcome(m.EditOperation.FILL, request=[op] * count)
    behavior, _ = asyncio.run(outcome.commit_and_hook(True, node, False))
    assert node.status.status is m.EvaluationStatus.Status.FAILURE
    assert node.status.reason.reason == "bad h(4)"
    assert node.age == session.age and not node._first_time and node.using is None
    node._execute_opr.assert_not_awaited()
    assert isinstance(session.launch_interaction, AsyncMock)
    session.launch_interaction.assert_not_awaited()
    if count == 1:
        assert behavior is m.EditFailureBehavior.TERMINATE_AND_REVERT
        assert isinstance(outcome.failure, m.CannotEdit_EvaluationFailed)
        assert outcome.committed == []
        node._delete_me.assert_called_once()
    else:
        assert behavior is m.EditFailureBehavior.CONTINUE
        assert outcome.committed == [node]
        node._delete_me.assert_not_called()
        node.rewrite_premises = ["h(3)"]
        asyncio.run(node._refresh_me_alone(False))
        assert callback.await_args_list == [
            call("IsaMini.check_looping_rules", ("$init", ["Test.wrap"], False, [name]))
            for name in ("h(4)", "h(3)")]
        assert node.status.status is m.EvaluationStatus.Status.SUCCESS
        node._execute_opr.assert_awaited_once()


def test_preflight_interrupt_propagates():
    _, node, _, _ = rewrite(m.IsabelleInterrupt([], None))
    with pytest.raises(m.IsabelleInterrupt):
        asyncio.run(node._refresh_me_alone(False))
    node._execute_opr.assert_not_awaited()


@pytest.mark.parametrize("answer", [[0], []])
def test_targets_land_on_the_looping_rule_after_a_proposition(answer):
    """check_looping_rules sees only the named facts, so its indexes are not positions in
    `using` once a proposition comes first."""
    pit = m.IsabelleFact_ProveInTime(m.IsaTerm.from_agent("b + 0 = b"), "P__I__T__0")
    raw = "raw subterm"
    _, node, callback, session = rewrite(
        [(0, "wrap", [("t", raw)])],
        using=[({"proposition": "b + 0 = b"}, pit), (WRAP_RULE, WRAP)])

    prompt = io.StringIO()

    async def choose(interaction):
        await interaction.prompt(0, m.MyIO(prompt))
        return await interaction.answer(m.AnswerIndexes(indexes=answer))
    session.launch_interaction = choose
    asyncio.run(node._refresh_me_alone(False))
    assert "b + 0 = b" not in prompt.getvalue()
    assert callback.await_args_list == [
        call("IsaMini.check_looping_rules", ("$init", ["Test.wrap"], False, ["h(4)"]))]
    simplified = node._execute_opr.await_args.args[1].arg[0]
    if answer:
        assert simplified == [(pit.pack(), None), (WRAP.pack(), [raw])]
        assert list(worker_lemmas._references(node)) == [pit, WRAP]
    else:
        assert simplified == [(pit.pack(), None)]
        assert list(worker_lemmas._references(node)) == [pit]
