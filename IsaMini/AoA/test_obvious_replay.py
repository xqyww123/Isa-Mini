"""Live refresh and final assembly must carry the same HAMMER record."""
from unittest.mock import AsyncMock, Mock

import pytest

from IsaMini.AoA import model


@pytest.fixture
def leaf():
    session = model.Session()
    model.bind_session_context(session)
    parent = Mock(id="goal1", _depth=1, _subgoal_level=0, _is_trivial=None)
    state = Mock(execute=AsyncMock(), refresh_facts=AsyncMock(return_value=[]))
    return model.Obvious(model.NodeConfig("1", state, parent), {"facts": []})


@pytest.mark.asyncio
async def test_refresh_packs_last_successful_method_and_replaces_it_on_fallback(leaf):
    result = leaf.resulting_state()
    first = model.SH_PRF_Msg("by simp", (12, 31))
    replacement = model.SH_PRF_Msg("by blast", (20, 47))
    result.messages = [first]
    await leaf._refresh_me_alone(False)
    assert leaf.ml_state.execute.await_args.args[0].pack() == ("HAMMER", ([], 30, None))

    leaf._on_upstream_change()
    fact = Mock()
    fact.pack.return_value = ("new_fact", None, None)
    leaf.ml_state.refresh_facts.return_value = [fact]
    result.messages = [replacement]
    await leaf._refresh_me_alone(False)
    refresh = leaf.ml_state.execute.await_args.args[0]
    assert refresh.pack() == ("HAMMER", ([fact.pack()], 30, (first.method, first.times_ms)))
    # The ML side can return a new method after failed replay. Both paths
    # must now use that method and its times with the refreshed facts.
    assembled = leaf.assemble()[0]
    assert assembled.arg[2] == (replacement.method, replacement.times_ms)
    assert leaf.the_operation().pack() == assembled.pack()
    await leaf._refresh_me_alone(False)
    assert leaf.ml_state.execute.await_args.args[0].pack() == assembled.pack()


@pytest.mark.asyncio
@pytest.mark.parametrize("messages", [[], [model.SH_PRF_Msg("", (0, 0))]])
async def test_success_without_record_does_not_reuse_stale_method(leaf, messages):
    leaf._found_proof = model.SH_PRF_Msg("by simp", (10, 20))
    leaf.resulting_state().messages = messages
    await leaf._refresh_me_alone(False)
    assert leaf.the_operation().arg[2] is None
    assert leaf.assemble()[0].arg[2] is None


@pytest.mark.parametrize(("name", "expected"), [
    ("y0.0", "?y0.0"), ("x0.12", "?x0.12"), ("?y0.0", "?y0.0"),
    ("'a.2", "?'a.2"), ("?'a.2", "?'a.2"), ("α.3", "?α.3"),
    (r"\<alpha>.3", r"?\<alpha>.3"), ("x'.1", "?x'.1"),
    ("y0", "y0"), ("?y0", "?y0"), ("A.x", "A.x"),
    ("A.x.1", "A.x.1"), ("1.0", "1.0"), (".0", ".0"),
    ("x.-1", "x.-1"), ("x.١", "x.١"), ("x.", "x."),
])
def test_indexed_instantiation_names(name, expected):
    fact = {"name": "r", "instantiations": [{"name": name, "value": "z"}]}
    assert model._fact_suffix(fact, for_pack=True) == f"[xwhere {expected} = ‹z›]"
    assert fact["instantiations"][0]["name"] == name


def test_braun_ih_in_obvious_rule_and_nested_discharge():
    ih = {"name": "Node.IH(1)", "instantiations": [
        {"name": "y0.0", "value": "x2"}, {"name": "x0.0", "value": "x1"}]}
    ref = model.IsabelleFact_Presented(
        ih["name"], model.IsaTerm.from_agent(ih["name"]), ih, [])
    expected = r"Node.IH(1)[xwhere ?y0.0 = \<open>x2\<close> and ?x0.0 = \<open>x1\<close>]"
    assert model.Minilang_Operation.HAMMER([ref], 30).pack()[1][0][0][0] == expected
    assert model._rule_source_with_attributes(ih["name"], ih) == expected
    outer = {"name": "r", "discharge": [ih]}
    assert model._rule_source_with_attributes("r", outer) == f"r[xOF {expected}]"


_VERDICT = "The goal is non-trivial and a step-by-step proof is required."


@pytest.mark.asyncio
@pytest.mark.parametrize(("message", "blocked"), [
    ('Syntax Error in Term Language.\nCannot parse "Node.IH(1)[xwhere ...]" as a fact reference', False),
    ("Type unification failed", False),
    ("The automatic prover failed internally; this is not a property of the goal", False),
    (model.Obvious._BREAKDOWN, False),
    ("Unknown error: Automatic proof fails. " + _VERDICT, False),
    ("Automatic proof fails. " + _VERDICT, True),
    ("Automatic proof fails on the subgoal:\n  P x\n" + _VERDICT, True),
    ("Automatic proof timed out (20 min). " + _VERDICT, True),
])
async def test_only_failed_search_blocks_retry(leaf, message, blocked):
    leaf.ml_state.execute.side_effect = model.IsabelleError([message], None)
    await leaf._refresh_me_alone(False)
    assert leaf.status.reason.reason == message
    config = model.NodeConfig("1", leaf.ml_state, leaf.parent)
    if blocked:
        with pytest.raises(model.GoalIsNontrivial):
            model.Obvious(config, {"facts": []})
    else:
        model.Obvious(config, {"facts": [{"name": "Node.IH(1)"}]})


@pytest.mark.asyncio
async def test_incomplete_facts_do_not_block_retry(leaf):
    leaf._facts_dropped = True
    leaf.ml_state.execute.side_effect = model.IsabelleError(
        ["Automatic proof fails. " + _VERDICT], None)
    await leaf._refresh_me_alone(False)
    assert leaf.parent._is_trivial is None


def presented(name, **attributes):
    return model.IsabelleFact_Presented(
        name, model.IsaTerm.from_agent(name), {"name": name, **attributes}, [])


@pytest.mark.asyncio
async def test_attribute_failure_skips_whole_reference_and_preserves_order(leaf):
    valid = presented("Node.IH(1)", instantiations=[{"name": "y0.0", "value": "x2"}])
    plain = presented("Trans")
    missing = model.IsabelleFact_Unfound({"name": "missing"})
    bad = presented("Node.IH(1)", instantiations=[{"name": "unknown", "value": "x2"}])
    nested = presented("rule", discharge=[{"name": "h", "flip": True}])
    flipped = presented("P", flip=True)
    fetched = [bad, valid, missing, plain, nested, valid, flipped]
    leaf._raw_facts = [f.fact for f in fetched]
    leaf.ml_state.fetch_facts = AsyncMock(return_value=fetched)
    leaf.ml_state.fact_propositions = AsyncMock(return_value=[(valid.pack()[0], "P")])
    leaf.resulting_state().messages = [model.SH_PRF_Msg("simp", (1, 2))]
    await leaf._refresh_me_alone(False)
    leaf.ml_state.fact_propositions.assert_awaited_once_with(
        [f.pack()[0] for f in (bad, valid, nested, flipped)])
    expected = [valid.pack(), plain.pack(), valid.pack()]
    assert leaf.ml_state.execute.await_args.args[0].pack()[1][0] == expected
    assert leaf.assemble()[0].pack()[1][0] == expected
    assert leaf._facts_dropped
    assert len(leaf.warnings) == 4
    for warning, fact in zip(leaf.warnings, [bad, missing, nested, flipped]):
        assert fact.name().unicode in warning.printer
    assert "not found" in leaf.warnings[1].printer
    assert "attributes" in leaf.warnings[2].printer


@pytest.mark.asyncio
async def test_recheck_attributes_after_upstream_change_and_allow_retry(leaf):
    f = presented("h", flip=True)
    leaf._raw_facts = [f.fact]
    leaf.ml_state.fetch_facts = AsyncMock(return_value=[f])
    leaf.ml_state.fact_propositions = AsyncMock(side_effect=[[(f.pack()[0], "x = y")], []])
    leaf.ml_state.refresh_facts.return_value = [f]
    leaf.resulting_state().messages = [model.SH_PRF_Msg("simp", (1, 2))]
    await leaf._refresh_me_alone(False)
    assert leaf.fact_refs == [f] and not leaf._facts_dropped
    leaf._on_upstream_change()
    leaf.ml_state.execute.side_effect = model.IsabelleError(
        ["Automatic proof fails. " + _VERDICT], None)
    await leaf._refresh_me_alone(False)
    assert leaf.ml_state.fact_propositions.await_count == 2
    assert leaf.fact_refs == [] and leaf._facts_dropped
    assert leaf.ml_state.execute.await_args.args[0].pack()[1][0] == []
    model.Obvious(model.NodeConfig("1", leaf.ml_state, leaf.parent), {"facts": []})


@pytest.mark.asyncio
async def test_unattributed_and_prove_in_time_need_no_extra_lookup(leaf):
    plain = presented("h")
    pit = model.IsabelleFact_ProveInTime(model.IsaTerm.from_agent("True"), "tmp")
    facts = [plain, pit, model.IsabelleFact_Unfound({"name": "missing"})]
    kept, warnings = await model._filter_obvious_facts(facts, leaf.ml_state)
    leaf.ml_state.fact_propositions.assert_not_called()
    assert kept == [plain, pit]
    assert len(warnings) == 1 and "missing" in warnings[0]


@pytest.mark.asyncio
async def test_attribute_lookup_transport_failure_propagates(leaf):
    leaf.ml_state.fact_propositions = AsyncMock(side_effect=ConnectionError("server lost"))
    with pytest.raises(ConnectionError):
        await model._filter_obvious_facts([presented("h", flip=True)], leaf.ml_state)
