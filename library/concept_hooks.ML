(*  Title:      library/concept_hooks.ML

Pure rule information and HOL candidate selection are independent exports.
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

end;
