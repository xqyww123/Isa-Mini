theory Concept_Hooks_Test
  imports Minilang.Minilang Concept.Concept
begin

text \<open>Needs an Isabelle with the concept patch; run by hand.  Minilang finds both concept
  exports: the rule information of Pure and the candidate selection of HOL.\<close>

concept 'a marked = point :: 'a + points :: "'a set" + assumes marked_point: "point \<in> points"

axiomatization base :: "nat marked"

ML \<open>
local
  val ctxt = \<^context>;
  val {concept_positions, consumes} = the Minilang_Concept_Hooks.concept;
  val th = Thm.trivial \<^cprop>\<open>marked base\<close>;
in
  val _ = \<^assert> (concept_positions ctxt th = [1] andalso consumes ctxt th = 1);
  val _ = \<^assert> (is_some Minilang_Concept_Hooks.selection);
end
\<close>

end
