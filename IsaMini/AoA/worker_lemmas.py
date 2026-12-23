"""Reuse named lemmas from the current live proof in worker openings."""
from collections.abc import Iterator

from Isabelle_RPC_Host import IsabelleError, IsabelleInterrupt, ascii_of_unicode

from . import model as m


def _references(node: m.Node) -> Iterator[m.IsabelleFact | None]:
    if isinstance(node, (m.Obvious, m.Chaining, m.Unfold, m.Tactic)):
        yield from node.fact_refs or ()
    elif isinstance(node, m.Derive):
        yield node.rule_ref
        yield from node.discharge_refs or ()
    elif isinstance(node, m.InferenceRule):
        yield node.rule_ref
    elif isinstance(node, m.Rewrite):
        # Mirror SIMPLIFY: users may have dropped some looping rules.
        for i, fact in enumerate(node.using or ()):
            if node.fact_targets and i < len(node.fact_targets) and node.fact_targets[i] == []:
                continue
            yield fact


def _discharges(fact: m.Fact) -> Iterator[str]:
    if "name" in fact:
        for premise in fact.get("discharge", []):
            if premise is not None:
                yield ascii_of_unicode(premise["name"])
                yield from _discharges(premise)


async def candidates(root: m.Node) -> list[str]:
    """Collect from attached, successful operations only. The tree is the
    source of truth after a delete, amendment, rollback or live replay."""
    names: dict[str, None] = {}
    pending = [root]
    while pending:
        node = pending.pop()
        if isinstance(node, m.NonLeaf_Node):
            pending.extend(reversed(node.sub_nodes))
        if node.status.status != m.EvaluationStatus.Status.SUCCESS:
            continue
        extra: list[str] = []
        for ref in _references(node):
            # Branch-local names can refer to different facts in another case.
            # The initial state already includes in-scope local premises.
            if isinstance(ref, m.IsabelleFact_Presented):
                if not ref.is_local and ref.expression:
                    names[ref.full_name] = None
                extra.extend(_discharges(ref.fact))
        if isinstance(node, m.CaseSplit_Like) and node._explicit_rule_name:
            extra.append(node._explicit_rule_name)
            if isinstance(node, (m.CaseSplit, m.Induction)) and node.rule_spec != "default":
                extra.extend(_discharges(node.rule_spec))
        # Attributes and case rules have no separate resolved fact object.
        # Classify their names in the original step's context.
        if extra and node.ml_state.initialized():
            for result in await node.ml_state.retrieve_entities_by_name(extra):
                if result is not None and isinstance(result.entity, m.IsabelleFact_Presented):
                    if not result.entity.is_local and result.entity.expression:
                        names[result.entity.full_name] = None
        # Same successful-operation message state used for hint notices:
        # after the leaf or just inside the block, never a speculative probe.
        state = node._hint_notice_state()
        if state is not None:
            for message in state.messages:
                if isinstance(message, m.Used_Lemmas_Msg):
                    names.update(dict.fromkeys(message.names))
    return list(names)


async def recommend(session: m.Session, state: m.Minilang_State, role: m.Role_Worker,
                    limit: int) -> list[str]:
    if not limit or not state.initialized():
        return []
    target = role.target
    count = len(target.sub_nodes) if isinstance(target, m.SubgoalMaker) else 1
    excluded = [ascii_of_unicode(n) for n in role.useful_lemmas]
    try:
        names = await candidates(session.root)
        if not names:
            return []
        chosen = await state.connection.callback(
            "IsaMini.mepo_used_facts", (state.name, names, excluded, limit, count))
    except IsabelleInterrupt:
        raise
    except IsabelleError as error:
        # Recommendations are advisory. Preserve the dispatcher's own list.
        session._log_meta("WORKER_MEPO_ERROR", error=str(error))
        return []
    session._log_meta("WORKER_MEPO", candidates=names, excluded=excluded,
                      limit=limit, selected=chosen)
    return list(chosen)
