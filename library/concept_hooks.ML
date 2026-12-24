(*  Title:      library/concept_hooks.ML

Pure rule information and HOL candidate selection are independent exports.
Session Concept's interface for Minilang is a third; Concept may load after Minilang, so it is
looked up in the current theory where it is used.
*)

structure Minilang_Concept_Hooks =
struct

val concept =
  @{optional_feature Rule_Cases.concept ::
    \<open>{concept_positions: Proof.context -> thm -> int list,
      consumes: Proof.context -> thm -> int}\<close>} (Context.the_global_context ());

val selection =
  @{optional_feature Induct.candidates ::
    \<open>{cases_candidates: Proof.context -> thm list -> term option list list ->
        {rule_fact: thm option, facts: thm list, candidates: thm list},
      induct_candidates: Proof.context -> Proof.context -> thm list ->
        term option list list -> thm list list}\<close>} (Context.the_global_context ());

val get_package =
  @{optional_feature Concept.minilang ::
    \<open>{extract_concepts: Proof.context -> attribute option,
      import_facts: (binding option * Position.T * thm) list -> Proof.context ->
        (string * thm list) list * Proof.context,
      is_concept_fact: theory -> term -> bool,
      xOF:
        {prove_premise: Proof.context -> thm -> term -> thm option,
         too_many: Proof.context -> {rule: thm, premises: int, facts: int} -> string,
         unfilled: Proof.context ->
           {rule: thm, read: thm, facts: (thm * Position.T) option list, i: int, fact: thm,
            pos: Position.T, current: thm, at: int} -> string} ->
        Proof.context -> (thm * Position.T) option list -> thm -> thm,
      concept_fact_tac: Proof.context -> int -> tactic}\<close>};

(*the interface in the theory of ctxt*)
fun package ctxt = get_package (Proof_Context.theory_of ctxt);

end;
