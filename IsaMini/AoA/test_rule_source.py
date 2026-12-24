"""Induction / CaseSplit source from rule resolution to packed op, without a REPL."""
import asyncio
from unittest.mock import AsyncMock, Mock, call

import pytest

from IsaMini.AoA import model as m
from IsaMini.AoA.test_user_operations import bare_session


def node_for(cls, spec, *replies):
    session = bare_session()
    session.retrieval_forking_mode = m.ForkingMode.FORKING_WITH_CTXT
    session.interactive_retrieval = m.InteractiveRetrievalMode.YES
    session.launch_interaction = AsyncMock(side_effect=AssertionError("unexpected interaction"))
    callback = AsyncMock(side_effect=replies)
    state = m.Minilang_State(Mock(callback=callback), "$init")
    arg = {"target_isabelle_term": "x", "rule": spec, "variables": []}
    node = cls.gen_single(arg).factory(m.NodeConfig("1", state, None))
    return node, callback, session


def resolve(node):
    return asyncio.run(node._resolve_rule(
        node.rule_spec, node.target_isabelle_term, [], node._case_kind))


def check_source(node, src):
    assert node._rule_resolved
    assert (node._resolved_rule_str.ascii if node._resolved_rule_str else None) == src
    cmd, args = node.beginning_opr().pack()
    assert args[{"INDUCT": 4, "CASE_SPLIT": 2}[cmd]] == src


NESTED = {
    "name": "r(2)", "instantiations": [{"name": "y", "value": "α ≤ β"}],
    "discharge": [None, {"name": "h", "flip": True}, None], "flip": True}
SOURCE = (r"r(2)[xwhere y = \<open>\<alpha> \<le> \<beta>\<close>, "
          r"Minilang.xOF _ h[xsymmetric], xsymmetric]")


@pytest.mark.parametrize("cls", [m.Induction, m.CaseSplit])
@pytest.mark.parametrize("spec,src", [
    ("default", None),
    ({"name": "nat.induct"}, "nat.induct"),
    ({"name": "int_induct", "instantiations": [{"name": "k", "value": "(0::int)"}]},
     r"int_induct[xwhere k = \<open>(0::int)\<close>]"),
    (NESTED, SOURCE),
    ({"english": "a rule"}, "Theory.rule"),
])
def test_analysis_and_op_use_same_source(cls, spec, src):
    node, callback, session = node_for(cls, spec, ([], [], None))
    if "english" in spec:
        async def retrieve(interaction):
            assert isinstance(interaction, m.Interaction_RetrieveForProof)
            assert interaction.single_choice
            return [m.IsabelleFact_Presented("Theory.rule", m.IsaTerm.from_agent("rule"), spec, [])]
        session.launch_interaction = retrieve
    assert resolve(node) is None
    if cls is m.Induction:
        callback.assert_awaited_once_with("IsaMini.analyze_induct", ("$init", "x", [], [], src))
    else:
        callback.assert_awaited_once_with("IsaMini.analyze_case_split", ("$init", "x", [], src))
    check_source(node, src)


def test_retry_extends_the_original_group_only_once():
    analysis = ("Theory.r", 1, ["?z < 3"], [], [("?z", "nat")])
    node, callback, session = node_for(m.CaseSplit, NESTED, ([], [], analysis), "bad", None)

    async def retry(interaction):
        assert isinstance(interaction, m.Interaction_InstantiateSchematics)
        assert interaction.rule_name.unicode == "r(2)"
        assert interaction.schematic_vars == [("?z", "nat")]
        with pytest.raises(m.Interaction_BadAnswer):
            await interaction.answer(m.AnswerInstantiate([("?z", "False")]))
        assert not node._rule_resolved and node._resolved_rule_str is None
        return await interaction.answer(m.AnswerInstantiate([("?z", "2")]))

    session.launch_interaction = retry
    assert resolve(node) is None
    bad = SOURCE[:-1] + r", xwhere ?z = \<open>False\<close>]"
    final = SOURCE[:-1] + r", xwhere ?z = \<open>2\<close>]"
    assert callback.await_args_list == [
        call("IsaMini.analyze_case_split", ("$init", "x", [], SOURCE)),
        call("IsaMini.validate_instantiation", ("$init", bad, [])),
        call("IsaMini.validate_instantiation", ("$init", final, []))]
    check_source(node, final)


@pytest.mark.parametrize("spec,name", [("default", "Theory.r"), ({"name": "r(2)"}, "r(2)")])
def test_first_attribute_on_an_auto_picked_or_indexed_rule(spec, name):
    analysis = ("Theory.r", 1, ["x < ?k"], [], [("?k", "nat")])
    node, callback, session = node_for(m.Induction, spec, ([], [], analysis), None)

    async def answer(interaction):
        return await interaction.answer(m.AnswerInstantiate([("?k", "α")]))

    session.launch_interaction = answer
    assert resolve(node) is None
    final = name + r"[xwhere ?k = \<open>\<alpha>\<close>]"
    callback.assert_awaited_with("IsaMini.validate_instantiation", ("$init", final, []))
    check_source(node, final)


def test_invalid_attribute_does_not_retry_the_bare_name():
    spec = {"name": "r", "instantiations": [{"name": "bad", "value": "1"}]}
    node, callback, _ = node_for(m.Induction, spec, m.IsabelleError(["unknown variable"], None))
    assert isinstance(resolve(node), m.FailureReason)
    assert not node._rule_resolved and node._resolved_rule_str is None
    callback.assert_awaited_once_with("IsaMini.analyze_induct",
        ("$init", "x", [], [], r"r[xwhere bad = \<open>1\<close>]"))
