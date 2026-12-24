"""Live refresh and final assembly must carry the same HAMMER record."""
from unittest.mock import AsyncMock, Mock

import pytest

from IsaMini.AoA import model


@pytest.fixture
def leaf():
    session = model.Session()
    model.bind_session_context(session)
    parent = Mock(id="goal1", _depth=1, _subgoal_level=0, _obvious_failures={})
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
    assert model._rule_source_with_attributes("r", outer) == f"r[Minilang.xOF {expected}]"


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
    assert leaf.status.reason.reason == (message.replace(_VERDICT, model.Obvious._RETRY) if blocked else message)
    config = model.NodeConfig("1", leaf.ml_state, leaf.parent)
    if blocked:
        with pytest.raises(model.GoalIsNontrivial):
            model.Obvious(config, {"facts": []})
    else:
        model.Obvious(config, {"facts": [{"name": "Node.IH(1)"}]})


@pytest.mark.asyncio
async def test_incomplete_facts_do_not_block_retry(leaf):
    leaf = retry(leaf, model.IsabelleFact_Unfound({"name": "new_root_bound"}))
    leaf.ml_state.execute.side_effect = model.IsabelleError(
        ["Automatic proof fails. " + _VERDICT], None)
    await leaf._refresh_me_alone(False)
    assert not leaf.parent._obvious_failures


def presented(name, **attributes):
    return model.IsabelleFact_Presented(
        name, model.IsaTerm.from_agent(name), {"name": name, **attributes}, [model.IsaTerm.from_agent("P")])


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


def retry(leaf, *facts):
    state = leaf.ml_state
    state.fetch_facts = AsyncMock(return_value=list(facts))
    state.refresh_facts = AsyncMock(return_value=list(facts))
    return model.Obvious(model.NodeConfig("1", state, leaf.parent),
                         {"facts": [f.fact for f in facts]})


@pytest.mark.asyncio
async def test_braun_changed_facts_get_a_second_search(leaf):
    facts = [presented(k) for k in ("fact0", "fact1", "Node.prem0", "Node1.prem0")]
    message = "Automatic proof fails on the subgoal:\n  0 < size x23\n" + _VERDICT
    leaf.ml_state.execute.side_effect = model.IsabelleError([message], None)
    first = retry(leaf, *facts)
    await first._refresh_me_alone(False)
    assert "0 < size x23" in first.status.reason.reason
    assert model.Obvious._RETRY in first.status.reason.reason
    again = retry(leaf, *reversed(facts), facts[0])
    await again._refresh_me_alone(False)
    assert again.status.reason == first.status.reason
    assert leaf.ml_state.execute.await_count == 1
    second = retry(leaf, *facts, presented("size_nonneg"))
    await second._refresh_me_alone(False)
    assert second.status.reason.reason == message
    await second._refresh_me_alone(False)
    assert second.status.reason.reason == message
    assert leaf.ml_state.execute.await_count == 2
    with pytest.raises(model.GoalIsNontrivial) as rejected:
        retry(leaf, presented("size.simps"))
    rejected.value.operation = model.EditOperation.FILL
    assert "failed twice" in str(rejected.value)
    model.Node._on_upstream_change(leaf.parent)
    await retry(leaf, *facts)._refresh_me_alone(False)
    assert leaf.ml_state.execute.await_count == 3


@pytest.mark.asyncio
async def test_retry_after_bad_fact_or_error_can_still_succeed(leaf):
    msg = "Automatic proof fails. " + _VERDICT
    leaf.ml_state.execute.side_effect = [
        model.IsabelleError([msg], None), model.IsabelleError([msg], None),
        model.IsabelleError(["Type unification failed"], None), None]
    await leaf._refresh_me_alone(False)
    invalid = retry(leaf, presented("a"), presented("bad", flip=True))
    leaf.ml_state.fact_propositions = AsyncMock(return_value=[])
    await invalid._refresh_me_alone(False)
    assert invalid._facts_dropped and len(leaf.parent._obvious_failures) == 1
    assert model.Obvious._DROPPED in invalid.status.reason.reason
    await retry(leaf, presented("b"))._refresh_me_alone(False)
    assert len(leaf.parent._obvious_failures) == 1
    good = retry(leaf, presented("c"))
    good.resulting_state().messages = [model.SH_PRF_Msg("simp", (1, 2))]
    await good._refresh_me_alone(False)
    assert good.status.status == model.EvaluationStatus.Status.SUCCESS
    assert not leaf.parent._obvious_failures


@pytest.mark.asyncio
async def test_changed_attributes_count_as_different_facts(leaf):
    leaf.ml_state.execute.side_effect = model.IsabelleError(
        ["Automatic proof fails. " + _VERDICT], None)
    for term in ("a", "b"):
        fact = presented("h", instantiations=[{"name": "x", "value": term}])
        leaf.ml_state.fact_propositions = AsyncMock(return_value=[(fact.pack()[0], term)])
        await retry(leaf, fact)._refresh_me_alone(False)
    assert leaf.ml_state.execute.await_count == 2
    assert len(leaf.parent._obvious_failures) == 2


@pytest.mark.asyncio
async def test_empty_collection_does_not_create_another_search(leaf):
    leaf.ml_state.execute.side_effect = model.IsabelleError(
        ["Automatic proof fails. " + _VERDICT], None)
    await leaf._refresh_me_alone(False)
    empty = model.IsabelleFact_Presented(
        "empty", model.IsaTerm.from_agent("empty"), {"name": "empty"}, [])
    duplicate = retry(leaf, empty)
    await duplicate._refresh_me_alone(False)
    assert duplicate.status.reason == leaf.status.reason
    assert leaf.ml_state.execute.await_count == 1


@pytest.mark.asyncio
async def test_failed_rewrite_reverts_without_reopening_obvious():
    from IsaMini.AoA.test_rewrite_premises import rewrite
    op, node, _, _ = rewrite(model.IsabelleError(["bad h(4)"], None))
    history = {frozenset(): model.FailureReason("first"),
               frozenset({("name", "h")}): model.FailureReason("second")}
    node.parent = Mock(_obvious_failures=history)
    outcome = model.EditOutcome(model.EditOperation.FILL, request=[op])
    await outcome.commit_and_hook(True, node, False)
    assert not outcome.committed
    assert node.parent._obvious_failures == history


def make_have(parent, step):
    op = model.Have.gen_single({"name": "h", "statement": {"english": "P", "conclusion": "P"}})
    node = op.factory(model.NodeConfig(step, Mock(), parent))
    node._refresh_me_alone = AsyncMock()
    node._refresh_all_after_me = AsyncMock()
    node.status = model.EvaluationStatus.Success(0)
    node._obvious_failures = {frozenset(): model.FailureReason("first"),
                              frozenset({("name", "h")}): model.FailureReason("second")}
    if parent is not None:
        parent.sub_nodes.append(node)
    return node


@pytest.mark.asyncio
@pytest.mark.parametrize("revert", [False, True])
async def test_constraint_change_resets_only_affected_searches(leaf, revert):
    outer = make_have(None, "1")
    before = make_have(outer, "1")
    changed = make_have(outer, "2")
    inner = make_have(changed, "1")
    after = make_have(outer, "3")
    if revert:
        changed.status = model.EvaluationStatus.Failure(0, model.FailureReason("bad premise"))
    error = await changed.add_constraints([{"name": "p", "term": "P"}])
    assert bool(error) == revert
    assert len(before._obvious_failures) == 2
    for node in (outer, changed, inner, after):
        assert len(node._obvious_failures) == (2 if revert else 0)


@pytest.mark.asyncio
async def test_failed_insertion_keeps_independent_tail_and_sibling_histories(leaf):
    outer = make_have(None, "1")
    target = make_have(outer, "1")
    after = make_have(outer, "2")
    target.ml_state.clone = AsyncMock(return_value=leaf.ml_state)
    leaf.ml_state.execute.side_effect = model.IsabelleError(
        ["Automatic proof fails. " + _VERDICT], None)
    history = outer._obvious_failures
    op = model.Obvious.gen_single({"facts": []})
    outcome = await target.insert_before_me([op])
    assert not outcome.committed
    assert isinstance(outcome.failure, model.CannotEdit_EvaluationFailed)
    assert outer._obvious_failures == history
    assert len(target._obvious_failures) == len(after._obvious_failures) == 2
    repeated = await target.insert_before_me([op])
    assert isinstance(repeated.failure, model.GoalIsNontrivial)
    assert leaf.ml_state.execute.await_count == 1
    assert outer._obvious_failures == history


@pytest.mark.asyncio
@pytest.mark.parametrize("kind", [model.Obvious, model.Chaining])
async def test_insert_have_restores_missing_fact_in_order(leaf, kind):
    state = leaf.ml_state
    state.initialized.return_value = True
    state.fetch_facts = model.Minilang_State.fetch_facts.__get__(state)
    state.refresh_facts = model.Minilang_State.refresh_facts.__get__(state)
    queries = []
    async def retrieve(items):
        names = [name for _, name in items]
        queries.append(names)
        def result(name):
            if name == "new_root_bound" and len(queries) % 2:
                return None, None
            fact = presented(name)
            return (fact.short_name, fact.expression, [], None, True), None
        return [result(n) for n in names]
    state._retrieve_entity_with_diagnostics = retrieve
    names = ["new_root_bound", "rec", "new_root_bound"]
    node = kind(model.NodeConfig("1", state, leaf.parent),
                {"facts": [{"name": n} for n in names], "name": "chain"})
    node.resulting_state().messages = [model.SH_PRF_Msg("simp", (10, 20))]
    for i in range(4):
        if i:
            node._on_upstream_change()
        await node._refresh_me_alone(False)
        assert queries[-1] == names
        expected = names if i % 2 else ["rec"]
        assert [fact.pack()[0] for fact in node.fact_refs] == expected
        assert len(node.warnings) == (0 if i % 2 else 2)
        if kind is model.Obvious:
            assert node._facts_dropped == (i % 2 == 0)
            live = state.execute.await_args.args[0].pack()[1]
            assert [f[0] for f in live[0]] == expected
            assert node.assemble()[0].pack()[1][0] == live[0]
            if i:
                assert live[2] == ("simp", (10, 20))


@pytest.mark.asyncio
async def test_restored_attribute_keeps_pit_and_skips_description(leaf):
    state = leaf.ml_state
    attr = presented("h", flip=True)
    pit = model.IsabelleFact_ProveInTime(model.IsaTerm.from_agent("True"), "tmp", ("simp", (1, 2)))
    missing = model.IsabelleFact_Unfound({"english": "a description"})
    leaf._raw_facts = [attr.fact, {"proposition": "True"}, missing.fact]
    state.fetch_facts = AsyncMock(return_value=[attr, pit, missing])
    state.validate_prove_in_time = AsyncMock(return_value=[None])
    state.fact_propositions = AsyncMock(side_effect=[[], [(attr.pack()[0], "P")]])
    state.refresh_facts = AsyncMock(return_value=[attr, pit])
    leaf.resulting_state().messages = []
    await leaf._refresh_me_alone(False)
    assert leaf.fact_refs == [pit]
    state.initialized.return_value = False
    await leaf._refresh_me_alone(False)
    assert leaf.fact_refs == [pit]
    state.refresh_facts.assert_not_awaited()
    state.initialized.return_value = True
    await leaf._refresh_me_alone(False)
    state.fetch_facts.assert_awaited_once()
    state.validate_prove_in_time.assert_awaited_once()
    state.refresh_facts.assert_awaited_once_with([attr, pit])
    assert leaf.fact_refs == [attr, pit]
    assert leaf._facts_dropped  # the description is still missing
    assert leaf.assemble()[0].pack()[1][0] == [attr.pack(), ("tmp", "True", ("simp", (1, 2)))]


@pytest.mark.asyncio
async def test_upstream_have_can_discharge_a_previously_rejected_proposition(leaf):
    state = leaf.ml_state
    cached = model.IsabelleFact_ProveInTime(model.IsaTerm.from_agent("P"), "p", ("simp", (1, 2)))
    late = model.IsabelleFact_ProveInTime(model.IsaTerm.from_agent("Q"), "q")
    leaf._raw_facts = [{"proposition": "Q"}, {"proposition": "P"}]
    state.fetch_facts = AsyncMock(return_value=[late, cached])
    state.refresh_facts = model.Minilang_State.refresh_facts.__get__(state)
    state.validate_prove_in_time = AsyncMock(side_effect=[["unknown", None], [None]])
    leaf.resulting_state().messages = []
    await leaf._refresh_me_alone(False)
    assert leaf.fact_refs == [cached] and leaf._facts_dropped and leaf.warnings
    leaf._on_upstream_change()
    await leaf._refresh_me_alone(False)
    assert not leaf._facts_dropped and not leaf.warnings
    assert leaf.fact_refs == [late, cached]
    await leaf._refresh_me_alone(False)
    assert [c.args[0] for c in state.validate_prove_in_time.await_args_list] == [["Q", "P"], ["Q"]]
    assert leaf.assemble()[0].pack()[1][0] == [late.pack(), ("p", "P", ("simp", (1, 2)))]
