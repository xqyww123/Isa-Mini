signature MINILANG_AGENT = sig

type budget = MiniLang_Agent_Config.budget
type cfg = MiniLang_Agent_Config.cfg

type var_name = {internal_name: string, external_name: string, typ_pretty: string}
type prem_name = {internal_term: term, external_name: string, pretty: string}
type bindings = var_name list * prem_name list

datatype ('term, 'fact) extended_fact =
    FactByName of 'fact
  | FactInTime of string (*assigned name*) * 'term (*statement to prove on-the-fly*)
               * (string * Phi_Proof_Store.times) option (*recorded proof: (rendered
                              method text, its replay's standard-machine times)
                              — shape follows HAMMER's cached_proof (stage 3a,
                              D37); NONE = never proven/recorded yet*)

datatype ('term, 'thm, 'fact) command =
    UNFOLD   of ('term, 'fact) extended_fact list
  | WITNESS  of 'term list
  | RULE     of ('term, 'fact) extended_fact list
              * (string * string) list list (*post-rule schematic instantiation rounds:
                            each round a list of (var-name, value-string) pairs;
                            same shape in xcmd and icmd, parsed at interpret time*)
  | CASE_SPLIT of 'term (*target*) * Minilang.opt_var_names
                * 'thm option (*rule*) * bool (*no_simp*)
                * (string * string) list list (*post-rule schematic instantiation rounds*)
  | INDUCT   of 'term (*target*) * Minilang.opt_var_names
              * 'term list (*arbitrary*)
              * 'fact list (*facts_to_generalize: in xcmd a raw name string; in
                            icmd a resolved `Facts.ref * Token.src list` — the
                            standard agent fact-ref path (see `read_fact`).
                            Supports `h`, `h(i)`, `h(1-3)`, `h[attr]`. *)
              * 'thm option (*rule*) * bool (*no_simp*)
              * (string * string) list list (*post-rule schematic instantiation rounds*)
  | NEXT_OR_END of ('term, 'fact) extended_fact list (*add lemmas*) * Minilang.opt_var_names
  | NEXT     of ('term, 'fact) extended_fact list (*add lemmas*) * Minilang.opt_var_names
  | END      of ('term, 'fact) extended_fact list (*add lemmas*)
  | CONCEPT_END of ('term, 'fact) extended_fact list
      (*END of an empty Have, after session Concept's search on its goal (Minilang.END_concept)*)
  | BRANCH   of (string option * string) list
  | HAVE     of string (*name*)
             * (string * string option) list (*fixes: var_name × type_string_opt*)
             * (string option * string) list (*assumes: premise_name_opt × prop_string*)
             * string (*conclusion*)
             * bool (*auto_apply*)
  | SUFFICES of (string * string option) list (*fixes*)
             * (string option * string) list (*assumes*)
             * string (*conclusion*)
  | OBTAIN   of (string * string option) list (*vars*) * (string option * string) list (*constraints*)
  | SORRY_NEXT    of Minilang.opt_var_names
  | SORRY_END_ALL of Minilang.opt_var_names
  | SORRY_ONLY
  | HAMMER   of ('term, 'fact) extended_fact list (*with facts*) * int (*timeout in seconds*)
              * (string * Phi_Proof_Store.times) option (*cached proof: method text, its
                              replay's standard-machine times; NONE = no cache*)
  | INTRO    of bindings option * bool
  | SPLIT_CONJS
  | SPLIT_CONJS2
  | SIMPLIFY of (('term, 'fact) extended_fact * term list option) list (*simp facts with optional targets*)
              * bool (*use_system_simps*)
              * string list (*premise_names*) * bool (*simplify_goal*)
              * bindings option
  | SPECIALIZE of string (*result name*)
              * ('term, 'fact) extended_fact (*rule*)
              * (string * 'term) list (*instantiations: var_name * term*)
              * ('term, 'fact) extended_fact option list (*NONE skips one premise*)
  | CHAINING of string option (*optional name; auto-generated if NONE*)
              * ('term, 'fact) extended_fact list (*facts to chain*)
  | DEFINE   of string (*function name*)
              * string option (*type expression, NONE = let Isabelle infer*)
              * string list (*equation clauses*)
              * string list (*BY_METRIC measures, [] = none*)
  | BIND_CASE of string
  | SKIP
  | CONTRADICTION of string (*hypothesis_binding_name*)
  | SETUP_REWRITING of string (*name, from Python*)
                    * (string * string option) list (*for_any: var_name × type_string_opt*)
                    * (string option * string) list (*conditions: name_opt × prop_string*)
                    * string (*redex*) * string (*residue*)
  | COMPUTE of string (*result name*) * 'term (*term to evaluate*)
  | INTERPRET of string (*qualifier: the imported facts are named `<qualifier>.<name>`*)
               * string (*locale name*)
               * (string * string) list
                   (*instantiations: (parameter name, Isabelle term).  All plain
                     strings in both xcmd and icmd -- the terms are checked by
                     Isabelle's locale-expression parser, so `check_command` just
                     passes this through.*)
  | INST_GOAL_VARS of (string * string) list
      (*instantiations: (var-name, value-string) pairs; a leading "'" in the
        name marks a type variable.  Plain strings in both xcmd and icmd —
        parsed at interpret time, same shape as one post-rule instantiation
        round.*)
  | USER of string (*the operation's name*)
          * Universal.universal (*its argument, in the type its registration hides;
                                  docs/USER_OPERATIONS.md*)
  | TACTIC of string                              (*tactic: full method name*)
           * string                               (*arguments, as written after the name in Isar*)
           * ('term, 'fact) extended_fact list    (*chained facts (Isar `using`)*)
           * (string * string) list list          (*post-rule schematic instantiation rounds, as RULE*)
           * Phi_Proof_Store.times option         (*standard-machine times of the live run;
                                                    NONE until assembled (docs/TACTIC_DESIGN.md)*)
  | CONCEPT_PREMISES of int list * ('term, 'thm, 'fact) command
      (*a CASE_SPLIT or INDUCT assembled with the concept premises in front of its cases that
        session Concept's search proved in the live run (Minilang.CONCEPT_PREMISES_PROVED);
        a replay proves exactly these*)
  | CONCEPT_IMPORT of bool * ('term, 'thm, 'fact) command
      (*a HAVE that imports the concept facts of its result under its name, as
        Minilang.HAVE_import: false in a live run, which imports where the result is a concept
        fact; true assembled where it did (Minilang.CONCEPT_FACTS_IMPORTED), a replay must import*)

type xcmd = (string, string, string) command
type icmd = (term, thm, Facts.ref * Token.src list) command

datatype exec_mode = datatype MiniLang_Agent_Config.exec_mode
type counters = MiniLang_Agent_Config.counters
type config = MiniLang_Agent_Config.config

val check_command : Minilang.state -> xcmd -> icmd
val reject_undeclared_frees : string -> string -> Minilang.state -> term list -> unit
val interpret_i : config -> icmd -> Minilang.state -> Minilang.state
val interpret : config -> xcmd -> Minilang.state -> Minilang.state

(* Replay post-rule schematic instantiation rounds on the post-rule state,
   folding Minilang.INST_GOAL_VARS over the (var-name, value-string) rounds.
   Each round is split by leading-"'" into type insts and term insts. *)
val apply_post_insts : (string * string) list list -> Minilang.state -> Minilang.state

val default_cfg : cfg * budget

exception FACT_IN_TIME_FAIL of term
(* Reporter message fired by pre_resolve_fact's LIVE no-record branch:
   (assigned fact name, rendered proof text, the fastforce's standard-machine
   times) of the FactInTime statement just proven, so Python can record the
   proof into the op's fact field (stage 3a, D37).  Mirrors Minilang.SH_PRF,
   plus the fact name — one op can carry several FactInTime facts. *)
exception FACT_PRF of string * string * Phi_Proof_Store.times
(* Reporter message fired by a TACTIC run that no record caps: the
   standard-machine times of the method's run.  Python records LIVE's into the
   op at assembly, so that a REPLAY is capped by embedded_replay_limits
   (docs/TACTIC_DESIGN.md); nothing reads a REPLAY's. *)
exception TACTIC_TIMES of Phi_Proof_Store.times
exception INTRO_BINDINGS of {
    missing: bindings,
    auto_introduced: bindings,
    final: bindings
  }
(* The explicit Intro used the silent standard_tac fallback, which rewrote the
   goal. Signals the Python side to print the resulting goal inline. *)
exception INTRO_STANDARDIZED
exception SIMPLIFY_FALLBACK_NOSYS
exception SIMPLIFY_FALLBACK_ONCE_SIMPROC
exception SIMPLIFY_TARGETS_STALE of string list (* names of discarded rules *)
(* (fact_name, pretty_printed_proposition) list — the derived facts produced by SPECIALIZE *)
exception SPECIALIZE_RESULT of (string * string) list
(* (function_name, pretty_type) — emitted after DEFINE so the Python side
   knows the inferred type when the user omitted the type field. *)
exception DEFINE_RESULT of string * string
exception SETUP_REWRITING_MAY_LOOP
exception COMPUTE_RESULT of string * string

val compute_bindings : Minilang.state -> string list -> string list -> bindings
val check_need_intro : Minilang.state -> bool

(* For the simplifier attempts of AoA's fallback chains (AUTO_SIMPLIFY, Goal_Preprocess.split_race):
   f on ctxt, NONE as soon as the simplifier reports a loop, where the Isabelle tree provides
   Raw_Simplifier.catch_loop (generic_mksimps); f ctxt elsewhere.  f must force its result. *)
val detecting_loops : (Proof.context -> thm option) -> Proof.context -> thm option

(* The goal of a statement proved in time (FactInTime, and the edit-time validator that mirrors
   it) and the context its proof runs in: prop's schematic variables fixed, the simplifier's loop
   detection at "skip" where the Isabelle tree provides it. *)
val prove_in_time_goal : term -> Proof.context -> thm * Proof.context

(* Classify a proven theorem and register it into the automatic reasoners
   (simpset / classical intro/elim set / splitter) that apply. Used by
   operations that opt into automatic propagation of their resulting fact.

   `auto_apply_attrib` is the ML-level attribute. It is also registered at
   theory load time under the name `mini_auto_apply` so it can be referenced
   from a `Token.src` when emitting binding attributes to Minilang.HAVE''. *)
val classify_thm : Proof.context -> thm -> string list
val auto_apply_attrib : attribute

val string_of_term : Proof.context -> term -> string
val string_of_term_main_syntax : term -> string
val string_of_type : Proof.context -> typ -> string
val string_of_type_full_sort : Proof.context -> typ -> string
val string_of_sort : Proof.context -> sort -> string

val read_term : Proof.context -> string -> term
val read_term_abbrev : Proof.context -> string -> term
val read_terms : Proof.context -> string list -> term list
val read_terms_with_type : Proof.context -> (typ * string) list -> term list
val read_prop : Proof.context -> string -> term
val read_prop_schematic : Proof.context -> string -> term
val read_props : Proof.context -> string list -> term list
val read_thms : Proof.context -> string -> thm list
val read_single_rule : Proof.context -> string -> thm
val read_method_text : Proof.context -> string -> Method.text
val check_authored_props : Proof.context -> string list -> string list -> unit
val check_authored_terms : Proof.context -> string list -> string list -> unit

end

structure MiniLang_Agent : MINILANG_AGENT = struct

type budget = MiniLang_Agent_Config.budget
type cfg = MiniLang_Agent_Config.cfg

val default_cfg : cfg * budget = ({auto_interpret_for_embedding = NONE}, {
      timeout_seconds = 14400,
      max_tool_calls = 10000,
      max_retries = 8
    })

type var_name = {internal_name: string, external_name: string, typ_pretty: string}
type prem_name = {internal_term: term, external_name: string, pretty: string}
type bindings = var_name list * prem_name list

exception INTRO_BINDINGS of {
    missing: bindings,
    auto_introduced: bindings,
    final: bindings
  }
(* The explicit Intro used the silent standard_tac fallback, which rewrote the
   goal. Signals the Python side to print the resulting goal inline. *)
exception INTRO_STANDARDIZED
exception SIMPLIFY_FALLBACK_NOSYS
exception SIMPLIFY_FALLBACK_ONCE_SIMPROC
exception SIMPLIFY_TARGETS_STALE of string list
(* (fact_name, pretty_printed_proposition) list — the derived facts produced by SPECIALIZE *)
exception SPECIALIZE_RESULT of (string * string) list
exception DEFINE_RESULT of string * string
exception SETUP_REWRITING_MAY_LOOP
exception COMPUTE_RESULT of string * string

datatype exec_mode = datatype MiniLang_Agent_Config.exec_mode
type counters = MiniLang_Agent_Config.counters
type config = MiniLang_Agent_Config.config

datatype ('term, 'fact) extended_fact =
    FactByName of 'fact
  | FactInTime of string * 'term * (string * Phi_Proof_Store.times) option

datatype ('term, 'thm, 'fact) command =
    UNFOLD   of ('term, 'fact) extended_fact list
  | WITNESS  of 'term list
  | RULE     of ('term, 'fact) extended_fact list
              * (string * string) list list (*post-rule schematic instantiation rounds:
                            each round a list of (var-name, value-string) pairs;
                            same shape in xcmd and icmd, parsed at interpret time*)
  | CASE_SPLIT of 'term (*target*) * Minilang.opt_var_names
                * 'thm option (*rule*) * bool (*no_simp*)
                * (string * string) list list (*post-rule schematic instantiation rounds*)
  | INDUCT   of 'term (*target*) * Minilang.opt_var_names
              * 'term list (*arbitrary*)
              * 'fact list (*facts_to_generalize: in xcmd a raw name string; in
                            icmd a resolved `Facts.ref * Token.src list` — the
                            standard agent fact-ref path (see `read_fact`).
                            Supports `h`, `h(i)`, `h(1-3)`, `h[attr]`. *)
              * 'thm option (*rule*) * bool (*no_simp*)
              * (string * string) list list (*post-rule schematic instantiation rounds*)
  | NEXT_OR_END of ('term, 'fact) extended_fact list (*add lemmas*) * Minilang.opt_var_names
  | NEXT     of ('term, 'fact) extended_fact list (*add lemmas*) * Minilang.opt_var_names
  | END      of ('term, 'fact) extended_fact list (*add lemmas*)
  | CONCEPT_END of ('term, 'fact) extended_fact list
      (*END of an empty Have, after session Concept's search on its goal (Minilang.END_concept)*)
  | BRANCH   of (string option * string) list
  | HAVE     of string (*name*)
             * (string * string option) list (*fixes: var_name × type_string_opt*)
             * (string option * string) list (*assumes: premise_name_opt × prop_string*)
             * string (*conclusion*)
             * bool (*auto_apply*)
  | SUFFICES of (string * string option) list (*fixes*)
             * (string option * string) list (*assumes*)
             * string (*conclusion*)
  | OBTAIN   of (string * string option) list (*vars*) * (string option * string) list (*constraints*)
  | SORRY_NEXT    of Minilang.opt_var_names
  | SORRY_END_ALL of Minilang.opt_var_names
  | SORRY_ONLY
  | HAMMER   of ('term, 'fact) extended_fact list (*with facts*) * int (*timeout in seconds*)
              * (string * Phi_Proof_Store.times) option (*cached proof: method text, its
                              replay's standard-machine times; NONE = no cache*)
  | INTRO    of bindings option * bool
  | SPLIT_CONJS
  | SPLIT_CONJS2
  | SIMPLIFY of (('term, 'fact) extended_fact * term list option) list (*simp facts with optional targets*)
              * bool (*use_system_simps*)
              * string list (*premise_names*) * bool (*simplify_goal*)
              * bindings option
  | SPECIALIZE of string (*result name*)
              * ('term, 'fact) extended_fact (*rule*)
              * (string * 'term) list (*instantiations: var_name * term*)
              * ('term, 'fact) extended_fact option list (*NONE skips one premise*)
  | CHAINING of string option (*optional name; auto-generated if NONE*)
              * ('term, 'fact) extended_fact list (*facts to chain*)
  | DEFINE   of string (*function name*)
              * string option (*type expression, NONE = let Isabelle infer*)
              * string list (*equation clauses*)
              * string list (*BY_METRIC measures, [] = none*)
  | BIND_CASE of string
  | SKIP
  | CONTRADICTION of string (*hypothesis_binding_name*)
  | SETUP_REWRITING of string (*name, from Python*)
                    * (string * string option) list (*for_any: var_name × type_string_opt*)
                    * (string option * string) list (*conditions: name_opt × prop_string*)
                    * string (*redex*) * string (*residue*)
  | COMPUTE of string (*result name*) * 'term (*term to evaluate*)
  | INTERPRET of string (*qualifier: the imported facts are named `<qualifier>.<name>`*)
               * string (*locale name*)
               * (string * string) list
                   (*instantiations: (parameter name, Isabelle term).  All plain
                     strings in both xcmd and icmd -- the terms are checked by
                     Isabelle's locale-expression parser, so `check_command` just
                     passes this through.*)
  | INST_GOAL_VARS of (string * string) list
      (*instantiations: (var-name, value-string) pairs; a leading "'" in the
        name marks a type variable.  Plain strings in both xcmd and icmd —
        parsed at interpret time, same shape as one post-rule instantiation
        round.*)
  | USER of string (*the operation's name*)
          * Universal.universal (*its argument, in the type its registration hides;
                                  docs/USER_OPERATIONS.md*)
  | TACTIC of string                              (*tactic: full method name*)
           * string                               (*arguments, as written after the name in Isar*)
           * ('term, 'fact) extended_fact list    (*chained facts (Isar `using`)*)
           * (string * string) list list          (*post-rule schematic instantiation rounds, as RULE*)
           * Phi_Proof_Store.times option         (*standard-machine times of the live run;
                                                    NONE until assembled (docs/TACTIC_DESIGN.md)*)
  | CONCEPT_PREMISES of int list * ('term, 'thm, 'fact) command
      (*a CASE_SPLIT or INDUCT assembled with the concept premises in front of its cases that
        session Concept's search proved in the live run (Minilang.CONCEPT_PREMISES_PROVED);
        a replay proves exactly these*)
  | CONCEPT_IMPORT of bool * ('term, 'thm, 'fact) command
      (*a HAVE that imports the concept facts of its result under its name, as
        Minilang.HAVE_import: false in a live run, which imports where the result is a concept
        fact; true assembled where it did (Minilang.CONCEPT_FACTS_IMPORTED), a replay must import*)

type xcmd = (string, string, string) command
type icmd = (term, thm, Facts.ref * Token.src list) command

(* Pretty printing configuration *)
val printing_cfg = {all_typ=false, bv_typ=true, constant_typ=false, free_typ=false, num_typ=true,
                    sorting=false, show_sort_P=NONE, show_type_P=NONE}

fun string_of_term ctxt =
    let val ctxt' = ctxt
              |> Config.put Printer.show_types false
              |> Config.put Printer.show_sorts false
              |> Config.put Printer.show_markup false
              |> Config.put Printer.show_structs false
              |> Config.put Printer.show_question_marks true
     in My_Object_Logic.atomize_term {strict=false} ctxt'
     #> Minilang.deconflict_bound_names
     #> RPC_Pretty.print_term printing_cfg ctxt'
    end

val string_of_term_main_syntax =
    string_of_term (Proof_Context.init_global \<^theory>\<open>Main\<close>)

fun string_of_type ctxt =
    let val ctxt' = ctxt
              |> Config.put Printer.show_types false
              |> Config.put Printer.show_sorts false
              |> Config.put Printer.show_markup false
              |> Config.put Printer.show_structs false
              |> Config.put Printer.show_question_marks true
     in RPC_Pretty.print_typ printing_cfg ctxt'
    end

fun string_of_type_full_sort ctxt =
    let val ctxt' = ctxt
              |> Config.put Printer.show_types true
              |> Config.put Printer.show_sorts true
              |> Config.put Printer.show_markup false
              |> Config.put Printer.show_structs false
              |> Config.put Printer.show_question_marks true
     in Syntax.pretty_typ ctxt'
     #> RPC_Pretty.plain_string
    end

fun string_of_sort ctxt =
    Syntax.pretty_sort ctxt #> RPC_Pretty.plain_string

fun string_of_thm ctxt th = string_of_term ctxt (Thm.prop_of th)

(* Unwrap Par_Exn: if all inner exceptions are ERROR, merge into one ERROR.
   Syntax.read_prop/read_term use Par_List.map_independent internally, which wraps
   exceptions in Par_Exn via release_all. This prevents handle ERROR from matching. *)
(* Rewrite Isabelle's terse "Unbound schematic variable: ?x" (raised by
   Proof_Context when an agent-authored term contains a schematic `?x`) into a
   directive the agent can act on.  Applied to every term reader below through
   `release_par_error`, so Witness / Induction / CaseSplit / instantiation
   values all share one message. *)
fun rewrite_term_read_error msg =
  (case try (unprefix "Unbound schematic variable: ") msg of
     SOME var => "The term must not contain the schematic variable " ^ var ^ "."
   | NONE => msg)

fun release_par_error exn =
  (case Par_Exn.dest exn of
    SOME exns =>
      let val msgs = map_filter (fn ERROR msg => SOME msg | _ => NONE) exns
      in if null exns orelse length msgs <> length exns
         then Exn.reraise exn
         else error (String.concatWith "\n" (map rewrite_term_read_error msgs))
      end
  | NONE =>
      (case exn of
         ERROR msg =>
           let val msg' = rewrite_term_read_error msg
           in if msg' = msg then Exn.reraise exn else error msg' end
       | _ => Exn.reraise exn))

(* Customized read functions with bound name deconfliction *)

(* All readers feed the agent string(s) as POSITIONED input via Inner_Syntax_Error
   so a parse failure marks the failing spot with 【parsing fails here】 (see that module).
   The list/typed variants implode each element under a distinct id, keeping the
   single batched read call (joint type inference unchanged).  On a non-position
   error the original exception propagates to the existing release_par_error. *)

fun read_term ctxt s =
  \<^try>\<open>Inner_Syntax_Error.read_positioned Syntax.read_term ctxt s
   catch exn => release_par_error exn\<close>
  |> Minilang.deconflict_bound_names

(* Like read_term, but in mode_abbrev: the checked term keeps non-internal
   abbreviation constants instead of expanding them. *)
fun read_term_abbrev ctxt s =
  \<^try>\<open>Inner_Syntax_Error.read_positioned Proof_Context.read_term_abbrev ctxt s
   catch exn => release_par_error exn\<close>
  |> Minilang.deconflict_bound_names

fun read_terms ctxt ss =
  \<^try>\<open>Inner_Syntax_Error.read_positioned_list Syntax.read_terms ctxt ss
   catch exn => release_par_error exn\<close>
  |> map (Minilang.deconflict_bound_names)

fun read_terms_with_type ctxt ss =
  \<^try>\<open>
    Inner_Syntax_Error.read_positioned_typed
      (fn ctxt' => fn tss =>
         map (fn (typ, raw_tm) =>
           Const ("_type_constraint_", typ --> typ) $ Syntax.parse_term ctxt' raw_tm) tss
         |> Syntax.check_terms ctxt')
      ctxt ss
   catch exn => release_par_error exn\<close>

fun read_prop ctxt s =
  \<^try>\<open>Inner_Syntax_Error.read_positioned Syntax.read_prop ctxt s
   catch exn => release_par_error exn\<close>
  |> Minilang.deconflict_bound_names

(* Like read_prop, but ALLOWS schematic variables (?x), used only by the
   Prove-In-Time fact path: the parsed Vars are later fixed/exported by
   pre_resolve_fact so the statement is proven as a general lemma.
   We must STRIP TERM BINDINGS before entering schematic mode: in mode_schematic
   Syntax.read_prop still runs Variable.expand_binds (proof_context.ML:716-717),
   which would SILENTLY substitute any ?name occurring in binds_of (e.g. ?thesis
   / ?this from auto_bind, or a let-bound ?P) with its bound term instead of
   keeping it as a generalizable schematic. Emptying the bind table guarantees
   every ?name stays a real schematic to be generalized. *)
fun read_prop_schematic ctxt s =
  let
    val ctxt_s = ctxt
      |> fold Variable.unbind_term (Vartab.keys (Variable.binds_of ctxt))
      |> Proof_Context.set_mode Proof_Context.mode_schematic
  in
    \<^try>\<open>Inner_Syntax_Error.read_positioned Syntax.read_prop ctxt_s s
     catch exn => release_par_error exn\<close>
    |> Minilang.deconflict_bound_names
  end

fun read_props ctxt ss =
  \<^try>\<open>Inner_Syntax_Error.read_positioned_list Syntax.read_props ctxt ss
   catch exn => release_par_error exn\<close>
  |> map (Minilang.deconflict_bound_names)

(*The strict lexer of agent-written Isar text (the theory's keywords minus
  the major ones): the tokens of a method text below, the argument tokens of
  a TACTIC.  A lexical error is an ERROR ("Outer lexical error: ...").*)
fun lex_embedded ctxt input =
  Parse.read_embedded ctxt (Keyword.no_major_keywords (Thy_Header.get_keywords' ctxt))
    (Scan.many Token.not_eof) input

(*The one reader of method text: a recorded split script, a cached hammer
  proof, a user operation's method argument.  The value comes from the plain
  text; a failure is reported the way read_term reports one -- the text,
  marked at the failing spot -- since the text may be the agent's own, and
  only through the four approved texts, never through a text of Isabelle's.*)
fun read_method_text ctxt text =
  let
    val tokens = lex_embedded ctxt
    val parse = Scan.error (Scan.finite Token.stopper (Parse.!!! (Method.parser 0)))
    (*the text marked where the failure lies: the same text read again
      positioned, a probe whose value is never used (Inner_Syntax_Error), the
      spot taken from its error's position markup or from its leftover token;
      the text unmarked when neither gives one*)
    val id = \<^unchecked_name>\<open>Minilang.method_text\<close>
    val positioned = Input.source true text (Position.put_id id Position.start, Position.none)
    fun located () =
      (case Exn.result (fn () => parse (tokens positioned)) () of
         Exn.Exn (ERROR msg) => Inner_Syntax_Error.last_offset (equal id) msg
       | Exn.Res (_, tok :: _) => Option.map (fn off => (off, off + 1)) (Position.offset_of (Token.pos_of tok))
       | _ => NONE)
      |> Option.mapPartial (Inner_Syntax_Error.mark_window text)
      |> the_default text
    fun fail prefix = error (prefix ^ located ())
    val toks = tokens (Input.string text) handle ERROR _ => fail "Outer syntax error: "
    val _ = if null toks then error "The tactic text is empty." else ()
    val ((m, _), rest) = parse toks handle ERROR _ => fail "Outer syntax error: "
    val _ = if null rest then () else fail "Unexpected text after the tactic: "
  in
    (*the name check alone, with the name the agent wrote*)
    Method.map_source (fn src =>
      Method.check_src ctxt src
      handle ERROR _ => error ("Undefined tactic: " ^ quote (Token.content_of (hd src)))) m
  end

(* Agent Hint Registry — proposition path. For each agent-authored prop string,
   parse it (plain) and fire any registered constant hint (notice/reject).
   Gated on `has_const_hints` so the hot path pays no extra parse when nothing
   is registered. Call this INSIDE an op's `Inner_Syntax_Error.guard` action
   thunk: a genuine parse error then still surfaces with the 【 】 marker, and a
   reject's `OPR_FAIL` (non-ERROR) propagates untouched through `guard`.

   `fix_names` are the op's own bound names (HAVE/SUFFICES `for_any`, OBTAIN
   vars). They are fixed (untyped) into the scan context so a bound var whose
   short name equals a registered const resolves to a `Free` here — exactly as
   it will in the op's authoritative parse — instead of the global `Const`,
   preventing a spurious hint fire (A2).

   The scan is best-effort: the authoritative parse is the op's own (e.g.
   `Minilang.HAVE`). If this standalone parse fails for ANY reason (a wrapped
   `Par_Exn`, a `TYPE`/`TERM`, or a plain `ERROR` — e.g. a still-missing type),
   swallow it and let the real op report it; never let scanning change the op's
   success/failure. Only `Interrupt` is re-raised; a `check_term` reject
   (`OPR_FAIL`, raised OUTSIDE the capture) still propagates. *)
fun check_authored_props ctxt fix_names strs =
  if Agent_Hint.has_const_hints ctxt
  then
    let
      val (_, ctxt') =
        Proof_Context.add_fixes (map (fn n => (Binding.name n, NONE, NoSyn)) fix_names) ctxt
      val ts =
        (case Exn.capture (fn () => read_props ctxt' strs) () of
           Exn.Res ts => ts
         | Exn.Exn e => if Exn.is_interrupt e then Exn.reraise e else [])
    in List.app (Agent_Hint.check_term ctxt') ts end
  else ()

(* Like check_authored_props but for authored TERM strings (not propositions) —
   e.g. post-rule instantiation values. Uses read_terms (no Trueprop wrapping)
   and is likewise best-effort: swallow any parse failure, re-raise only
   Interrupt, and let a hint reject (OPR_FAIL, outside the capture) propagate. *)
fun check_authored_terms ctxt fix_names strs =
  if Agent_Hint.has_const_hints ctxt andalso not (null strs)
  then
    let
      val (_, ctxt') =
        Proof_Context.add_fixes (map (fn n => (Binding.name n, NONE, NoSyn)) fix_names) ctxt
      val ts =
        (case Exn.capture (fn () => read_terms ctxt' strs) () of
           Exn.Res ts => ts
         | Exn.Exn e => if Exn.is_interrupt e then Exn.reraise e else [])
    in List.app (Agent_Hint.check_term ctxt') ts end
  else ()

(* Extract types of leading existential quantifiers from a goal *)
fun extract_leading_ex_types goal =
  let
    fun strip_ex (Const(\<^const_name>\<open>Trueprop\<close>, _) $ t) = strip_ex t
      | strip_ex (Const(\<^const_name>\<open>Ex\<close>, Type(_, [T, _])) $ Abs (_, var_T, body)) =
          var_T :: strip_ex body
      | strip_ex (Const(\<^const_name>\<open>Ex1\<close>, Type(_, [T, _])) $ Abs (_, var_T, body)) =
          var_T :: strip_ex body
      | strip_ex (Const(\<^const_name>\<open>Set.Bex\<close>, _) $ _ $ Abs (_, var_T, body)) =
          var_T :: strip_ex body
      | strip_ex _ = []
  in strip_ex goal
  end

(* Extract types from the leading goal of a state *)
fun get_witness_types s =
  let val st = Minilang.leading_proof_sequent_of s
   in if Thm.no_prems st then [] else extract_leading_ex_types (Thm.major_prem_of st)
  end

(* Resolve the state an Intro should introduce from. If the leading goal
   already needs Intro, that is the subject. Otherwise — ONLY when
   `allow_fallback` is set (an explicit/agent-issued Intro, never an
   auto-injected one) — try ONE `standard_tac` step silently (report is
   captured, not forwarded) via the no-`maintain` state-level raw_apply,
   accepting it only when it yields exactly one new goal that itself needs
   Intro. NONE means Intro cannot proceed. `report (Goals gs)` carries the new
   subgoals, so its length is the new-goal count. The returned `bool` is whether
   the standard_tac fallback was used (false for a direct need_intro hit). *)
fun resolve_intro_state allow_fallback (s: Minilang.state) : (Minilang.state * bool) option =
  if Minilang.need_intro (Minilang.leading_proof_sequent_of s)
  then SOME (s, false)
  else if not allow_fallback then NONE
  else
    let
      val ctxt = Minilang.context_of s
      val n_new = Unsynchronized.ref ~1
      fun report (Minilang.Goals gs) = n_new := length gs
        | report _ = ()
    in
      case try (Minilang.raw_apply_state "" report
                  (CONTEXT_TACTIC (Classical.standard_tac ctxt [])) NONE) s of
        SOME s' =>
          if !n_new = 1
             andalso Minilang.need_intro (Minilang.leading_proof_sequent_of s')
          then SOME (s', true) else NONE
      | NONE => NONE
    end

fun AUTO_INTRO (counters:counters) (opt_bindings: bindings option) (allow_fallback: bool)
               (s:Minilang.state)
  : bindings * Minilang.state =
  let
    val st = Minilang.leading_proof_sequent_of s

    (* Extract provided bindings, use empty lists if NONE *)
    val (provided_var_names, provided_prem_names) = the_default ([], []) opt_bindings

    (* Flag: whether to report missing bindings *)
    val report_missing = is_some opt_bindings
  in
    (* Step 1: Check if INTRO is applicable, possibly after one silent
       standard_tac step that exposes an intro-able goal (explicit Intro only). *)
    case resolve_intro_state allow_fallback s of
      NONE =>
      if allow_fallback then
        (* Explicit Intro with nothing to introduce, even after one silent
           standard_tac step: an agent mistake — fail loudly and show the
           current goal rather than silently doing nothing. (Auto-injected
           Intro keeps the silent no-op below.) *)
        let
          val ctxt = Minilang.context_of s
                       |> Config.put Printer.show_markup false
          val goal_str =
            (case Minilang.goals_of' st of
               g :: _ => string_of_term ctxt g
             | [] => string_of_term ctxt (Thm.prop_of st))
        in
          raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
            "Nothing to intro. There is no leading variable or premise to introduce in the goal:\n  "
            ^ goal_str)
        end
      else
      let
        (* No leading ⋀/⟹/∀/⟶ to introduce: nothing is bound. Still emit
           INTRO_BINDINGS so the Python side's invariant (exactly one per
           INTRO op) holds. Provided bindings fall entirely into `missing`,
           filtered the same way as the success path below. *)
        val missing_vars = if report_missing
          then filter (fn {internal_name, external_name, ...} =>
                 external_name <> internal_name) provided_var_names
          else []
        val missing_prems = if report_missing then provided_prem_names else []
        val _ = Minilang.get_reporter () (Minilang.Internal (INTRO_BINDINGS {
          missing = (missing_vars, missing_prems),
          auto_introduced = ([], []),
          final = ([], [])
        }))
        (* Also emit `Goals` so the Python side's unified count-based
           block-opening check in `SubgoalMaker` sees "no new subgoals
           opened" for this no-op Intro.  Use `goals_of'` (not
           `Thm.prems_of`) because the state may be in Minilang's
           protected form with nested `HOL.GOAL` wrappers, where
           `prems_of` would only walk the outer `Pure.imp` chain.  We
           `take 1` — the state is unchanged, so it's semantically one
           "unchanged leading goal", matching `report_goal`. *)
        val _ = Minilang.get_reporter ()
                  (Minilang.Goals (Minilang.goals_of' st |> take 1))
      in (([], []), s) end
    | SOME (intro_s, used_fallback) =>
      let
        val ctxt = Minilang.context_of intro_s
            |> Config.put Printer.show_markup false
        val st = Minilang.leading_proof_sequent_of intro_s

        (* Step 2: Extract quantified variables and premises from goal *)
        val goal_term = Thm.prop_of st
                    |> Logic.dest_implies |> fst
                    |> Minilang.deconflict_bound_names
        val (vars, prems0, _) = Minilang.strip_meta_and_hol_hhf goal_term

        (* strip_meta_and_hol_hhf leaves dangling Bound indices in prems;
           substitute them with Free variables so that aconv matching against
           provided_prem_names (which contain Free-based internal_terms from
           compute_bindings) works correctly. *)
        val frees = rev (map Free vars)
        val prems = map (fn t => Term.subst_bounds (frees, t)) prems0

        (* Step 3: Process variables - try to match with provided names, auto-generate if not found *)
        val (var_bindings, matched_var_names, _) =
          let
            (* For each quantified variable in goal, try to find a match in provided names *)
            val (bindings_with_flags, _) =
              fold_map (fn (internal_name, var_ty) => fn name_ctx =>
                case find_first (fn {internal_name = pn, ...} => pn = internal_name) provided_var_names of
                  SOME {external_name, ...} =>
                    (* Matched: use provided external name *)
                    let val (actual_name, name_ctx') = Minilang_Aux.variant_name external_name name_ctx
                     in (((internal_name, actual_name, var_ty), SOME external_name), name_ctx')
                    end
                | NONE =>
                    (* Not matched: auto-generate using internal name *)
                    let val (actual_name, name_ctx') = Minilang_Aux.variant_name internal_name name_ctx
                     in (((internal_name, actual_name, var_ty), NONE), name_ctx')
                    end
              ) vars (Variable.names_of ctxt)

            val names = map (#2 o fst) bindings_with_flags
            val (_, ctxt') = Variable.add_fixes names ctxt
            val matched = map_filter snd bindings_with_flags

            val bindings = map (fn ((in_name, ex_name, ty), _) =>
                             {internal_name = in_name,
                              external_name = ex_name,
                              typ_pretty = string_of_type ctxt' ty})
                           bindings_with_flags
           in (bindings, matched, ctxt')
          end

        (* Convert var_bindings to opt_var_names for Minilang.INTRO *)
        val minilang_var_names = SOME (map (SOME o #external_name) var_bindings)

        (* Step 4: Process premises. Find matching agent-provided binding
           per goal prem; otherwise auto-generate a name via counter. *)
        val prem_counter = #prem_counter counters
        val (prem_names_for_intro, matched_prem_terms) =
          let
            val counter_start = Synchronized.value prem_counter
            (* Bindings are per ATOM: a conj premise destructured by
               INTRO_split_prem_conj gives base(1), base(2), ..., all carrying the
               origin premise's term.  Collapse each run of one base back into the
               single goal premise it came from. *)
            val provided_groups =
              provided_prem_names
              |> map (fn {external_name, internal_term, ...} => (external_name, internal_term))
              |> Minilang_Aux.unflatten_facts
              |> map (fn (base, atoms) => (base, snd (hd atoms)))
            (* The match CONSUMES the binding: the term is not a key, since two goal
               premises can be aconv-identical (`⟦A ∧ B; A ∧ B⟧ ⟹ …`).  A
               non-consuming `find_first` gives both the same name; INTRO' then merges
               them into one `note_thmss` group (`bindings_grouped`, library/proof.ML),
               breaking the one-group-per-premise invariant `prem_bindings_final`
               relies on -- UnequalLengths. *)
            val (names_with_flags, (final_counter, _)) =
              fold_map (fn prem_term => fn (counter_val, avail) =>
                case find_index (fn (_, t) => t aconv prem_term) avail
                  of ~1 =>
                       let val name = "premise" ^ string_of_int counter_val
                        in ((SOME name, NONE), (counter_val + 1, avail))
                       end
                   | i =>
                       let val (base, _) = nth avail i
                        in ((SOME base, SOME prem_term), (counter_val, nth_drop i avail))
                       end
              ) prems (counter_start, provided_groups)
            val _ = Synchronized.change prem_counter (K final_counter)
            val matched = map_filter snd names_with_flags
           in (map fst names_with_flags, matched)
          end

        (* Step 5: Call INTRO. INTRO's F destructures conj prems when
           INTRO_split_prem_conj is on, and flatten_facts produces
           base(1..N) entries in facts'. *)
        val ((params', facts'), s') =
          Minilang.INTRO Minilang.SINGLE_GOAL NONE
                         minilang_var_names (SOME prem_names_for_intro) intro_s

        (* Step 6: Extract context from the new state *)
        val ctxt' = Minilang.context_of s'

        (* Step 7: Build var_bindings and prem_bindings with pretty printing from new context *)
        val var_bindings_final = map2 (fn {internal_name, external_name, ...} => fn (_, ty) =>
                                         {internal_name = internal_name,
                                          external_name = external_name,
                                          typ_pretty = string_of_type ctxt' ty})
                                       var_bindings params'

        (* Each goal prem may expand to multiple atoms in facts' (flatten_facts
           emits base(1..N) when the prem was destructured). unflatten_facts
           groups contiguous atoms by base name, preserving each atom's flat
           external name. All atoms of one group share the origin prem's term
           as internal_term. grouped_facts is parallel to prems by design
           (one group per goal premise). *)
        val grouped_facts = Minilang_Aux.unflatten_facts facts'
        val prem_bindings_final =
          flat (map2 (fn prem_term => fn (_, atoms) =>
                        map (fn (name, prop) =>
                              {internal_term = prem_term,
                               external_name = name,
                               pretty = string_of_term ctxt' prop}) atoms)
                     prems grouped_facts)

        (* Step 8: Compute missing bindings (provided but not used in goal) *)
        (* Only report variables where external_name != internal_name *)
        val missing_vars = if report_missing
          then filter (fn {internal_name, external_name, ...} =>
                 external_name <> internal_name andalso
                 not (member (op =) (map fst vars) internal_name)) provided_var_names
          else []

        (* For premises, report all missing bindings *)
        val missing_prems = if report_missing
          then filter (fn {internal_term, ...} =>
                 not (exists (fn p => p aconv internal_term) prems)) provided_prem_names
          else []

        (* Step 9: Compute auto-introduced bindings (in goal but not matched with provided) *)
        val auto_vars = filter (fn {internal_name, ...} =>
                          not (member (op =) matched_var_names internal_name))
                        var_bindings_final

        val auto_prems = filter (fn {internal_term, ...} =>
                           not (exists (fn u => u aconv internal_term) matched_prem_terms))
                         prem_bindings_final

        (* Step 10: Send INTRO_BINDINGS message with three fields *)
        val _ = Minilang.get_reporter () (Minilang.Internal (INTRO_BINDINGS {
          missing = (missing_vars, missing_prems),
          auto_introduced = (auto_vars, auto_prems),
          final = (var_bindings_final, prem_bindings_final)
        }))

        (* When the silent standard_tac fallback rewrote the goal, tell the
           Python side so it prints the resulting goal inline at the node. *)
        val _ = if used_fallback
                then Minilang.get_reporter () (Minilang.Internal INTRO_STANDARDIZED)
                else ()

        (* Step 11: Emit `Goals` with the actual subgoal terms Intro
           opened as direct children.  The state stored on the stack is
           in Minilang's protected form — `protect_goals` nests
           successive subgoals inside `HOL.GOAL` wrappers — so
           `Thm.prems_of` would only walk the outer `Pure.imp` chain
           and under-count.  `Minilang.goals_of'` walks through the
           nested GOALs and returns the correct list of terms.  Done at
           AUTO_INTRO (the agent-facing boundary) rather than inside
           INTRO'' to prevent double-emit when INTRO'' is called
           internally by SIMPLIFY / CRUSH / TRANSPARENT_INTRO'. *)
        val _ = Minilang.get_reporter ()
                  (Minilang.Goals (Minilang.goals_of'
                                     (Minilang.leading_proof_sequent_of s')))

        (* Step 12: Return results *)
      in
        ((var_bindings_final, prem_bindings_final), s')
      end
  end

(* The Goals message is emitted by Minilang.SPLIT_CONJS/SPLIT_CONJS2 themselves
   (library/proof.ML, report_split_goals) with only the NEWLY split conjuncts —
   emitting the full frame list here would count sibling goals as children. *)
val AUTO_SPLIT_CONJS  : Minilang.state -> Minilang.state = Minilang.SPLIT_CONJS
val AUTO_SPLIT_CONJS2 : Minilang.state -> Minilang.state = Minilang.SPLIT_CONJS2

(* Compute bindings for the leading proof goal by binding provided names in order.
   When Minilang.INTRO_split_prem_conj is on (the default for the agent) and a
   prem is conj-shaped, a single provided name expands into multiple entries
   with (prem, SOME k) internal_term and "name(k)" external_name — mirroring
   what AUTO_INTRO will emit. *)
fun compute_bindings (s:Minilang.state)
                     (var_names: string list) (fact_names: string list)
  : bindings =
  (* compute_bindings only runs for an explicit Intro that supplied bindings
     (auto-injected Intros carry none), so the fallback is always allowed here. *)
  case resolve_intro_state true s of
    NONE => ([], [])
  | SOME (intro_s, _) =>
      let
        val ctxt = Minilang.context_of intro_s
                  |> Config.put Printer.show_markup false
        val st = Minilang.leading_proof_sequent_of intro_s

        (* Extract quantified variables and premises from goal *)
        val goal_term = Thm.prop_of st |> Logic.dest_implies |> fst
                     |> Minilang.deconflict_bound_names
        val (vars, prems0, _) = Minilang.strip_meta_and_hol_hhf goal_term

        (* strip_meta_and_hol_hhf strips Abs binders without substituting
           the bound variables, so prems0 may contain dangling Bound indices.
           Replace them with Free variables so that downstream pretty-printing
           (string_of_term) does not crash with fastype_of: Bound.
           vars is outermost-first; Bound 0 is the innermost (last) var. *)
        val frees = rev (map Free vars)
        val prems = map (fn t => Term.subst_bounds (frees, t)) prems0

        (* Check length constraints *)
        val num_vars = length vars
        val num_prems = length prems
        val num_var_names = length var_names
        val num_fact_names = length fact_names

        (* Partial bindings are allowed: the first num_var_names quantifiers
           get the provided names, the rest are auto-named by AUTO_INTRO.
           Over-specification is still rejected. *)
        val _ = if num_var_names > num_vars
                then raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
                       "Too many variable names: goal has " ^ string_of_int num_vars ^
                       " leading quantifier(s) but " ^ string_of_int num_var_names ^
                       " name(s) were provided")
                else ()

        val _ = if num_fact_names > num_prems
                then raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
                       "Too many fact names: goal has " ^ string_of_int num_prems ^
                       " premise(s) but " ^ string_of_int num_fact_names ^
                       " name(s) were provided")
                else ()

        (* Bind variables in order: var_names[i] -> vars[i] *)
        val var_bindings =
          let
            val pairs = ListPair.zip (var_names, vars)
            val names = map fst pairs
            val (_, ctxt') = Variable.add_fixes names ctxt
           in map (fn (ex_name, (in_name, ty)) =>
                    {internal_name = in_name,
                     external_name = ex_name,
                     typ_pretty = string_of_type ctxt' ty})
                  pairs
          end

        (* Bind premises in order: fact_names[j] -> prems[j].
           deep_destruct_term returns [prem_term] when INTRO_split_prem_conj
           is off, or the atom list when on. Each atom becomes one FactBinding
           with external_name "base(k)"; singleton cases become one entry with
           external_name = base. All entries for the same prem share
           internal_term = the original prem term. *)
        val prem_bindings =
          let
            val pairs = ListPair.zip (fact_names, prems)
            fun one (ex_name, prem_term) =
              case Minilang.deep_destruct_term ctxt prem_term of
                [_] => [{internal_term = prem_term,
                         external_name = ex_name,
                         pretty = string_of_term ctxt prem_term}]
              | atoms =>
                  map_index (fn (i, atom) =>
                    {internal_term = prem_term,
                     external_name = ex_name ^ "(" ^ string_of_int (i+1) ^ ")",
                     pretty = string_of_term ctxt atom}) atoms
           in maps one pairs
          end
      in
        (var_bindings, prem_bindings)
      end

(* Check if the leading proof goal needs INTRO (i.e., has quantified variables or premises) *)
fun check_need_intro (s:Minilang.state) : bool =
  let val st = Minilang.leading_proof_sequent_of s
   in Minilang.need_intro st
  end


(** Simplifier loops (ai-artifacts/AOA_SIMP_LOOP_PLAN.md) **)

(*The loop detection's option, the catch of its LOOP and the step bound, where the Isabelle
  tree provides them (generic_mksimps); NONE elsewhere.  Looked up in the theory where they are
  used, since a provider may come later than this file.*)
val get_loop_detection =
  @{optional_feature Raw_Simplifier.loop_detection :: \<open>string Config.T\<close>}
val get_limited_steps =
  @{optional_feature Simp_Steps.limited ::
    \<open>int -> (Proof.context -> thm) -> Proof.context -> thm option\<close>}
val get_catch_loop =
  @{optional_feature Raw_Simplifier.catch_loop ::
    \<open>(unit -> thm option) -> (unit -> thm option) -> unit -> thm option\<close>}

local

fun map_loop_detection f ctxt =
  (case get_loop_detection (Proof_Context.theory_of ctxt) of
    SOME detection => f detection ctxt
  | NONE => ctxt)

in

(*ctxt with the loop detection at value, where the tree provides its option*)
fun put_loop_detection value = map_loop_detection (fn detection => Config.put detection value)

(*ctxt with the loop detection as ctxt0 has it*)
fun restore_loop_detection ctxt0 =
  map_loop_detection (fn detection => Config.restore detection ctxt0)

end

(*Under "error" a reported loop ends f at once; a LOOP raised after f returns would escape the
  catch*)
fun detecting_loops f ctxt =
  (case get_catch_loop (Proof_Context.theory_of ctxt) of
    SOME catch_loop => catch_loop (fn () => f (put_loop_detection "error" ctxt)) (K NONE) ()
  | NONE => f ctxt)

(*The simplifier steps an attempt of AUTO_SIMPLIFY may take, where the tree provides
  Simp_Steps.limited together with the detection's option*)
val simplify_step_limit =
  Attrib.setup_config_int \<^binding>\<open>AoA_simplify_step_limit\<close> (K 100000)

exception ATTEMPT_UNFINISHED

(*f ctxt as one attempt of AUTO_SIMPLIFY, under detecting_loops: bounded by
  AoA_simplify_step_limit simplifier steps and by three times the simplify timeout where the tree
  provides Simp_Steps.limited and the detection's option, by the simplify timeout elsewhere;
  ATTEMPT_UNFINISHED where a bound or a reported loop ends it*)
fun bounded_attempt f ctxt =
  let
    val thy = Proof_Context.theory_of ctxt
    val secs = Config.get ctxt Pre_Simproc.simplify_timeout_seconds
    val (timeout, bounded) =
      (case (get_loop_detection thy, get_limited_steps thy) of
        (SOME _, SOME limited) => (3 * secs, limited (Config.get ctxt simplify_step_limit) f)
      | _ => (secs, SOME o f))
  in
    (case Timeout.apply (Time.fromSeconds timeout) (detecting_loops bounded) ctxt of
      SOME th => th
    | NONE => raise ATTEMPT_UNFINISHED)
    handle Timeout.TIMEOUT _ => raise ATTEMPT_UNFINISHED
  end

fun AUTO_SIMPLIFY
    (counters: counters)
    (simp_thms: thm list)
    (targeted_thms: (thm * term list) list)
    (use_system_simps: bool)
    (premise_names: string list)
    (simplify_goal: bool)
    (user_bindings_opt: bindings option)
    (s: Minilang.state)
    : Minilang.state =
  let
    val ctxt = Minilang.context_of s
    val prem_counter = #prem_counter counters

    (* Extract provided bindings, use empty lists if NONE *)
    val (provided_var_names, provided_prem_names) = the_default ([], []) user_bindings_opt
    val report_bindings = is_some user_bindings_opt

    (* Track matched premise bindings during naming function execution *)
    val matched_prem_terms_ref = Unsynchronized.ref []
    val matched_var_names_ref = Unsynchronized.ref []
    val vars_before_ref = Unsynchronized.ref ([] : (string * typ) list)
    val prems_before_ref = Unsynchronized.ref ([] : term list)

    (* Variable naming function: batch process all variables with deconfliction *)
    fun naming_vars_fn (vars: (string * typ) list) : string list =
      let
        (* Store the vars for later use *)
        val _ = vars_before_ref := vars

        (* Use fold_map to thread name context through all variables *)
        val (names, _) = fold_map (fn (var_name, var_ty) => fn name_ctx =>
          case find_first (fn {internal_name, ...} => internal_name = var_name) provided_var_names of
            SOME {external_name, ...} =>
              let val (actual_name, name_ctx') = Minilang_Aux.variant_name external_name name_ctx
                  val _ = matched_var_names_ref := var_name :: !matched_var_names_ref
              in (actual_name, name_ctx')
              end
          | NONE =>
              (* Auto-generate using internal name with deconfliction *)
              let val (actual_name, name_ctx') = Minilang_Aux.variant_name var_name name_ctx
              in (actual_name, name_ctx')
              end
        ) vars (Variable.names_of ctxt)
      in names
      end

    (* Premise naming function: batch process all premises *)
    fun naming_prems_fn (prem_terms: term list) : string list =
      Synchronized.change_result prem_counter (fn counter_start =>
        let
          (* Store the prem_terms for later use *)
          val _ = prems_before_ref := prem_terms

          (* A literal premiseN(i) can shadow a new group's displayed member.
             Reserve those bases and all provided names, including later ones. *)
          val ((_, visible), _) = Minilang.context_of_leading_goal (Minilang.print_state s)
          val reserved = Symtab.make_set (map Minilang_Aux.base_name
            (map fst visible @ map #external_name provided_prem_names))
          val facts = Proof_Context.facts_of ctxt
          fun fresh i =
            let val name = "premise" ^ string_of_int i
            in
              if Symtab.defined reserved name orelse Facts.defined facts (Facts.intern facts name)
              then fresh (i + 1)
              else (name, i + 1)
            end

          (* Use fold_map to thread counter through all premises. *)
          val (names, final_counter) = fold_map (fn prem_term => fn counter_val =>
            case find_first (fn {internal_term, ...} => internal_term aconv prem_term)
                            provided_prem_names of
              SOME {external_name, ...} =>
                let val _ = matched_prem_terms_ref := prem_term :: !matched_prem_terms_ref
                    val base = Minilang_Aux.base_name external_name
                in (base, counter_val)
                end
            | NONE => fresh counter_val
          ) prem_terms counter_start
        in
          (names, final_counter)
        end)

    (* A target can occur only in a selected premise. Discard a rule if
       any of its targets has disappeared from the requested scope. *)
    val search_terms =
      if null targeted_thms then []
      else (if simplify_goal then [Thm.prop_of (Minilang.leading_proof_sequent_of s)] else []) @
        map Thm.prop_of (Minilang.resolve_simplify_premises ctxt premise_names)
    val (valid_targeted, stale_targeted) =
      List.partition (fn (_, targets) =>
        forall (fn tgt => exists (Term.exists_subterm (fn t => Term.aconv (t, tgt))) search_terms) targets
      ) targeted_thms

    val fell_back_targets_stale = not (null stale_targeted)

    (* Detect self-looping user rules among non-targeted simp_thms and partition them *)
    fun thm_loops thm =
      exists (fn meta_eq =>
        Looping_Simp.simp_rule_may_loop
          {only_check_local = false, ignore_cond = false, local_ignore_cond = true,
           schematize_local_frees = false}
          ctxt (Thm.prop_of meta_eq))
      (Raw_Simplifier.mksimps ctxt thm)
    val (looping_thms, safe_thms) = List.partition thm_loops simp_thms

    (* An attempt (use_sys, all_once) builds its own stateful simprocs: once-simprocs and targeted
       ones fire a limited number of times, so a retry must not inherit what an earlier attempt
       used up. *)
    fun simplify (use_sys, all_once) =
      let
        val (thms, once_simprocs) =
          if all_once then ([], Looping_Simp.thms_to_once_simprocs ctxt simp_thms)
          else (safe_thms, Looping_Simp.thms_to_once_simprocs ctxt looping_thms)
        val simprocs = once_simprocs @ Minilang.thms_to_targeted_simprocs ctxt valid_targeted
      in
        Minilang.SIMPLIFY_GOAL_AND_PREMISES thms simprocs use_sys premise_names simplify_goal
          (SOME naming_prems_fn) (SOME naming_vars_fn) bounded_attempt s
      end

    (* The fallback chain: with the system simplifiers if asked, then without, then each rule
       fired at most once; the last only if some rule is not flagged, or it repeats the one
       before. An attempt that a bound or a reported loop ends gives way to the next. *)
    val attempts =
      (if use_system_simps then [(true, false)] else []) @ [(false, false)] @
      (if null safe_thms then [] else [(false, true)])
    fun first_finished [] =
          raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
            "Simplification did not finish. The rewriting rules may cause an infinite loop.")
      | first_finished ((attempt as (use_sys, all_once)) :: rest) =
          (simplify attempt, use_system_simps andalso not use_sys, all_once)
          handle ATTEMPT_UNFINISHED => first_finished rest

    val (((params', facts'), s'), fell_back_nosys, fell_back_once) = first_finished attempts

    (* Always build and report bindings *)
    val _ =
      let
        val ctxt' = Minilang.context_of s'
        val matched_prem_terms = !matched_prem_terms_ref
        val matched_var_names = !matched_var_names_ref

        (* Build final variable bindings from params' returned by SIMPLIFY *)
        val var_bindings_final =
          map2 (fn (internal_name, _) => fn (external_name, ty) =>
            {internal_name = internal_name,
             external_name = external_name,
             typ_pretty = string_of_type ctxt' ty})
          (!vars_before_ref) params'

        (* Build final premise bindings from facts' returned by SIMPLIFY.
           INTRO' may split conjunction premises (INTRO_split_prem_conj),
           so facts' can have more entries than prems_before_ref.
           Group by base name to restore 1:1 alignment with the original
           premise terms, then flatten the per-atom bindings. *)
        val facts_grouped = Minilang_Aux.unflatten_facts facts'
        val prem_bindings_final =
          map2 (fn prem_term => fn (_, atoms) =>
            map (fn (flat_name, exterm) =>
              {internal_term = prem_term,
               external_name = flat_name,
               pretty = string_of_term ctxt' exterm}) atoms
          ) (!prems_before_ref) facts_grouped
          |> flat

        (* Compute missing variable bindings - provided but not in vars_before *)
        val missing_vars =
          if report_bindings then
            filter (fn {internal_name, ...} =>
              not (exists (fn (vn, _) => vn = internal_name) (!vars_before_ref))) provided_var_names
          else []

        (* Compute missing premise bindings - provided but not in prems_before *)
        val missing_prems =
          if report_bindings then
            filter (fn {internal_term, ...} =>
              not (exists (fn prem_term => prem_term aconv internal_term) (!prems_before_ref))) provided_prem_names
          else []

        (* Compute auto-introduced variables - not matched during naming *)
        val auto_vars =
          if report_bindings then
            filter (fn {internal_name, ...} =>
              not (member (op =) matched_var_names internal_name))
            var_bindings_final
          else []

        (* Compute auto-introduced premises - not matched during naming *)
        val auto_prems =
          if report_bindings then
            filter (fn {internal_term, ...} =>
              not (exists (fn t => t aconv internal_term) matched_prem_terms))
            prem_bindings_final
          else []

        (* Always report via INTRO_BINDINGS exception *)
        val _ = Minilang.get_reporter () (Minilang.Internal (INTRO_BINDINGS {
          missing = (missing_vars, missing_prems),
          auto_introduced = (auto_vars, auto_prems),
          final = (var_bindings_final, prem_bindings_final)
        }))
      in () end

    val _ = if fell_back_nosys
            then Minilang.get_reporter ()
                   (Minilang.Internal SIMPLIFY_FALLBACK_NOSYS)
            else ()
    val _ = if fell_back_once
            then Minilang.get_reporter ()
                   (Minilang.Internal SIMPLIFY_FALLBACK_ONCE_SIMPROC)
            else ()
    val _ = if fell_back_targets_stale
            then let val stale_names = map (fn (thm, _) =>
                        Thm_Name.print (Thm.get_name_hint thm)
                        handle ERROR _ => "<unnamed>") stale_targeted
                 in Minilang.get_reporter ()
                      (Minilang.Internal (SIMPLIFY_TARGETS_STALE stale_names))
                 end
            else ()
  in
    s'
  end

exception FACT_IN_TIME_FAIL of term
exception FACT_PRF of string * string * Phi_Proof_Store.times
exception TACTIC_TIMES of Phi_Proof_Store.times

(* Limits for replaying a record embedded in the op stream (HAMMER's
   cached_proof, FactInTime's recorded proof): the proof store's formula with
   3 s of slack, kept apart from the store's 1 s by decision (2026-09-07). *)
val embedded_replay_limits = Phi_Proof_Store.replay_limits_with (Time.fromSeconds 3)

fun prove_in_time_goal prop ctxt =
  let
    val (prop', inner) =
      ctxt |> put_loop_detection "skip" |> yield_singleton (Variable.import_terms true) prop
  in (Goal.init (Thm.cterm_of inner prop'), inner) end

(* Resolve FactInTime: prove the statement, register in context, return FactByName.
   FactByName passes through unchanged. Threads updated context via fold.
   The assigned name comes from the FactInTime tuple (set by Python).
   Three branches on (recorded proof, exec_mode) — stage 3a, D37:
   recorded (either mode) replays the recorded text; LIVE without a record
   searches via run_mepo_and_render and reports the found text through
   FACT_PRF; REPLAY without a record searches the same way — graceful
   degradation, never an error (author ruling; deliberately UNLIKE HAMMER's
   REPLAY branch). *)
fun pre_resolve_fact _ (FactByName fref) ctxt = (fref, ctxt)
  | pre_resolve_fact exec_mode (FactInTime (assigned_name, prop, recorded)) ctxt =
      let
          (* `prop` may contain schematic vars (parsed via read_prop_schematic).
             prove_in_time_goal fixes them (term Vars -> Frees, type Vars -> TFrees)
             into `inner`; `ctxt` (outer) is the pre-import context, so the later
             export generalizes ONLY these freshly-fixed vars, never the prop's
             pre-existing locals. With no schematic, import/export are no-ops. *)
          val (goal, inner) = prove_in_time_goal prop ctxt
          (* The search half of fast_mepo_tac (same pool, same max_facts
             config), but keeping the rendered proof text fast_mepo_tac keeps
             internal — the recorder has to report that text (fast_mepo_tac in
             agent context, enable_proof_store = false, would drop it). *)
          fun search cached report =
            let val max_facts = Config.get inner Phi_Sledgehammer_Solver.fast_mepo_max_facts
                val lazy_facts = Phi_Sledgehammer_Solver.facts_as_mepo_lazy_facts true inner
                val (st', prf_str, time) =
                      Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10)
                        max_facts lazy_facts [] [] cached 1 goal
                val _ = if report
                        then Minilang.get_reporter ()
                               (Minilang.Internal (FACT_PRF (assigned_name, prf_str,
                                                             Phi_Proof_Store.standard_time time)))
                        else ()
             in st' end
             handle Phi_Sledgehammer_Solver.Auto_Fail _ => raise FACT_IN_TIME_FAIL prop
                  | Timeout.TIMEOUT _ => raise FACT_IN_TIME_FAIL prop
          (* Replay a recorded proof text under embedded_replay_limits.
             On any failure of the recorded text, fall back to the search of
             the current mode — bounded (10s), so acceptable even on replay,
             matching the REPLAY-no-record graceful-degradation ruling; in
             LIVE the fallback also re-reports a fresh FACT_PRF, refreshing
             the stale record (HAMMER's live fallback, likewise). *)
          fun replay_recorded cached (prf, times) =
            let val kws = Keyword.no_major_keywords
                            (Thy_Header.get_keywords (Proof_Context.theory_of inner))
             in snd (Phi_Sledgehammer_Solver.replay_mepo_proof kws (embedded_replay_limits times)
                                                                1 prf (cached, goal))
            end
          (* `cached`: `inner` with a table of the concept cache of its own, for the
             replay and the search together *)
          fun prove cached () =
            (case (recorded, exec_mode) of
                (SOME record, _) =>
                  (\<^try>\<open>replay_recorded cached record
                    catch _ => (fn () => search cached (exec_mode = LIVE)) ()\<close>)
              | (NONE, LIVE) => search cached true
              | (NONE, REPLAY) => search cached false)
          val proved =
            Phi_Sledgehammer_Solver.with_concept_cache prove inner ()
            handle ERROR _ => raise FACT_IN_TIME_FAIL prop
          val thm0 = Goal.finish inner proved
          val thm = singleton (Variable.export inner ctxt) thm0
          val ((_, _), ctxt') = Minilang.note_thms_handed
                ((Binding.name assigned_name, []), [([thm], [])]) ctxt
      in ((Facts.Named ((assigned_name, Position.none), NONE), []), ctxt') end

fun pre_resolve_facts exec_mode ctxt facts =
  fold_map (pre_resolve_fact exec_mode) facts ctxt

(* Resolve extended facts to a flat thm list (for SIMPLIFY, UNFOLD) *)
fun resolve_to_thms exec_mode ctxt facts =
  let val (refs, ctxt') = pre_resolve_facts exec_mode ctxt facts
  in maps (Attrib.eval_thms ctxt' o single) refs
  end

(* Resolve extended facts to fact refs, threading context (for RULE, HAMMER, END, NXT) *)
fun resolve_to_refs exec_mode ctxt facts = pre_resolve_facts exec_mode ctxt facts

fun resolve_to_override exec_mode ctxt facts =
  let val (refs, ctxt') = resolve_to_refs exec_mode ctxt facts
  in (ctxt', {add = refs, del = [], only = false}) end

(* Resolve extended facts and update Minilang state's context *)
fun with_resolved_refs exec_mode s facts f =
  let val ctxt = Minilang.context_of s
      val (refs, ctxt') = resolve_to_refs exec_mode ctxt facts
      val s' = Minilang.map_context (K ctxt') s
  in f s' refs end

fun with_resolved_override exec_mode s facts f =
  let val ctxt = Minilang.context_of s
      val (ctxt', ovr) = resolve_to_override exec_mode ctxt facts
      val s' = Minilang.map_context (K ctxt') s
  in f s' ovr end

(* Resolve the defining session of a Const by looking up its entry in the
   consts name space, then reading the first dotted component of the owning
   theory's long name (e.g. "HOL.List" → "HOL"). *)
fun session_of_const ctxt (Const (c, _)) =
      (let val space = Consts.space_of (Proof_Context.consts_of ctxt)
           val {theory_long_name, ...} = Name_Space.the_entry space c
        in case Long_Name.explode theory_long_name of
             [] => NONE
           | s :: _ => SOME s
       end handle ERROR _ => NONE)
  | session_of_const _ _ = NONE

fun is_user_predicate ctxt t =
  case session_of_const ctxt (Term.head_of t) of
    SOME s => s <> "HOL" andalso s <> "Pure"
  | NONE => false

(* An intro rule in the user's sense: the theorem has at least one premise,
   and the head of the conclusion is a constant whose defining session is
   neither HOL nor Pure. *)
fun chk_user_intro ctxt th =
  let val prop = Thm.prop_of th
      val concl = Logic.strip_assums_concl prop
      val prems = Logic.strip_assums_hyp prop
      val concl' = case concl of \<^Const>\<open>Trueprop\<close> $ t => t | t => t
   in not (null prems) andalso is_user_predicate ctxt concl' end

fun classify_thm ctxt th =
  let val is_intro = chk_user_intro ctxt th
      val kinds = []
      val kinds = if Phi_Sledgehammer_Solver.chk_elim th
                    then "elim" :: kinds else kinds
      val kinds = if Phi_Sledgehammer_Solver.chk_split th
                    then "split" :: kinds else kinds
      val kinds = if is_intro then "intro" :: kinds else kinds
      (* Per spec: intro ⇒ also register as simp. Independent equations also
         qualify as simp rules. *)
      val kinds = if is_intro orelse
                     Phi_Sledgehammer_Solver.chk_simp (Thm.prop_of th)
                    then "simp" :: kinds else kinds
   in kinds end

(* Attribute form of the classifier. Runs at `note_thmss` time (i.e. once the
   fact has actually been proven and is being bound into the context), which
   is the only point where the `thm` is stable. Classifies the theorem and
   directly registers it into the underlying simpset / classical set / split
   set via the corresponding ML APIs — no round-trip through the attribute
   name table, which would be both wasteful and fragile. *)
val auto_apply_attrib : attribute =
  Thm.declaration_attribute (fn th => fn context =>
    let val pctxt = Context.proof_of context
        val kinds = classify_thm pctxt th
        fun apply_kind "simp"  = Simplifier.map_simpset (Raw_Simplifier.add_simp th)
          | apply_kind "split" = Simplifier.map_simpset (Splitter.add_split th)
          | apply_kind "intro" =
              (fn ctx => the_default ctx
                           (#1 (Classical.unsafe_intro NONE (ctx, th))))
          | apply_kind "elim"  =
              (fn ctx => the_default ctx
                           (#1 (Classical.unsafe_elim NONE (ctx, th))))
          | apply_kind _       = I
     in fold apply_kind kinds context
    end)

(* Names bound by the current goal's *leading* binders that an `Intro` would
   introduce (meta `⋀`, object `∀`, bounded `∀`), recursing through leading
   `⟹`/`⟶` premises only.  Used to tell apart "you referred to a goal parameter
   you have not Intro'd yet" (harmless but unintended) from a genuine stray/typo.
   Mirrors the positive cases of `Minilang.need_intro`.

   LEADING-ONLY ON PURPOSE — this collector is for `reject_stray_assumption_frees`
   (Branch / Suffices / Obtain), which, when a stray free turns out to be a goal
   binder, advises the agent to "introduce it with Intro first".  That advice
   only WORKS for a leading ∀/⋀: `Intro` peels the goal's OUTERMOST binders, but
   a variable bound deep under ∃ (or inside a comprehension / premise binder) it
   cannot reach at all — reaching that needs `Witness`/`Obtain` instead.  So a
   deeper binder must NOT be classified as a "goal parameter" here, or we'd emit
   an instruction the agent literally cannot carry out.  This is exactly why this
   stays leading-only while the term guard uses the RECURSIVE `term_binder_names`
   below — see the note there for the other half of the contrast. *)
fun leading_intro_var_names t =
  (case t of
     Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (n, _, b) => n :: leading_intro_var_names b
   | Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ b => leading_intro_var_names b
   | Const (\<^const_name>\<open>Trueprop\<close>, _) $ x => leading_intro_var_names x
   | Const (\<^const_name>\<open>HOL.All\<close>, _) $ Abs (n, _, b) => n :: leading_intro_var_names b
   | Const (\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ b => leading_intro_var_names b
   | Const (\<^const_name>\<open>Ball\<close>, _) $ _ $ Abs (n, _, b) => n :: leading_intro_var_names b
   | _ => [])

fun goal_intro_var_names s =
  (case Minilang.leading_goal_data s of
     (SOME (_, g), _) => leading_intro_var_names g
   | (NONE, _) => [])

(* Every bound-variable name occurring ANYWHERE in a term — under any quantifier
   (∀/∃/⋀/Ball/Bex/…) or λ — collected recursively, not just along the leading
   binder chain (contrast `leading_intro_var_names`).

   RECURSIVE ON PURPOSE — this collector is for `reject_undeclared_frees`
   (Witness / Induction / CaseSplit / instantiation values).  Those ops' terms
   are NOT planted as hypotheses, so a free in them can never trigger the THM-0
   "generalize: variable free in assumptions" bug that the assumption guard
   exists to prevent.  The term guard's only job is therefore to ask "is this
   name a typo the agent invented?": any variable the goal binds — even one deep
   under ∃ / a comprehension — is NOT a typo, so it is silently PASSED THROUGH
   (left to auto-Intro / the op itself / the kernel downstream).  Passing through
   needs no judgement about whether the binder is reachable by `Intro`, so
   recursing over the WHOLE goal is exactly right.  The assumption guard cannot do
   this: it must REJECT a stray free (not pass it), and its "Intro first" advice
   is only valid for leading binders — hence it keeps the leading-only
   `leading_intro_var_names`.  See that function for the other half of the
   contrast.  (e.g. `Induction (Suc n)` on `∀n. P n`, or an instantiation value
   mentioning an `m` bound deep inside the goal: all passed through here.) *)
fun term_binder_names t =
  (case t of
     Abs (n, _, b) => insert (op =) n (term_binder_names b)
   | u $ v => union (op =) (term_binder_names u) (term_binder_names v)
   | _ => [])

fun goal_binder_names s =
  (case Minilang.leading_goal_data s of
     (SOME (_, g), _) => term_binder_names g
   | (NONE, _) => [])

(* Shared rejection message for undeclared free variable(s) in an agent-authored
   term/proposition.  `opr_kind` names the operation ("Branch"/"Witness"/…) and
   `subject_noun` the thing at fault ("statement"/"witness term").  Shared by
   `reject_undeclared_frees` (term ops), `reject_stray_assumption_frees`
   (assumption-introducing ops) and the Witness pre-check below. *)
fun undeclared_free_msg opr_kind subject_noun names =
  let val many = length names > 1 in
    "This " ^ opr_kind ^ " mentions the free variable" ^ (if many then "s " else " ") ^
    commas (map quote names) ^ ", which " ^ (if many then "are" else "is") ^
    " not declared in scope. This indicates a bug in your " ^ subject_noun ^
    ": check whether you mistyped " ^ (if many then "a name" else "the name") ^ "."
  end

(* Reject an agent-authored term that mentions a genuinely undeclared free
   variable — one that is neither fixed in the current context NOR a variable
   bound ANYWHERE in the current goal.  A typo guard shared by Witness, Induction
   (target / arbitrary), CaseSplit, and instantiation values: such a ghost is
   almost always a mistyped name, and proceeding leaves a silently wrong /
   unprovable state.  A variable the goal binds — a leading ∀/⋀, or one nested
   under ∃ / a bounded quantifier / λ — is deliberately NOT treated as a ghost:
   an op may legitimately name it (e.g. `Induction (Suc n)` on `∀n. P n`), and it
   is left to the downstream machinery (auto-Intro / the op itself), not reported
   here.  Schematic `?x` likewise need no handling — the term readers reject them
   upstream (see `rewrite_term_read_error`). *)
fun reject_undeclared_frees opr_kind subject_noun s terms =
  let
    val ctxt = Minilang.context_of s
    val goal_params = goal_binder_names s
    val ghosts =
      fold (fn t =>
             fold (fn (nm, _) =>
                     if Variable.is_fixed ctxt nm orelse member (op =) goal_params nm
                     then I else insert (op =) nm)
                  (Term.add_frees t []))
           terms []
      |> rev
  in
    if null ghosts then ()
    else raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
           undeclared_free_msg opr_kind subject_noun ghosts)
  end

(* Fold the recorded post-rule instantiation rounds onto the post-rule
   state. Per round: parse each var-name to an indexname, partition into
   type insts (?'a) and term insts (?x) by leading "'", then apply the
   2-phase Minilang.INST_GOAL_VARS primitive (types first, then terms).
   The instantiation VALUE strings are agent-supplied; INST_GOAL_VARS runs on the
   plain strings, and a parse failure is re-probed positioned for a 【 】 marker
   (term values via read_term, type values via read_typ) (M1). *)
fun apply_post_insts rounds state =
  fold (fn round => fn st =>
    let
      val ctxt = Minilang.context_of st
      val parsed = map (fn (name, value) => (Minilang_Aux.parse_var name, value)) round
      val (tinsts, insts) =
        List.partition (fn (idx, _) => Minilang_Aux.is_tvar_name (Minilang_Aux.VN_IndexName idx))
          parsed
      fun reprobe () =
        case Inner_Syntax_Error.marker_strings Syntax.read_term ctxt (map snd insts) of
          SOME m => SOME m
        | NONE => Inner_Syntax_Error.marker_strings Syntax.read_typ ctxt (map snd tinsts)
    in Inner_Syntax_Error.guard reprobe (fn () =>
         ( check_authored_terms ctxt [] (map snd insts)
         ; reject_undeclared_frees "Instantiation" "instantiation value" st
             (read_terms ctxt (map snd insts))
         ; Minilang.INST_GOAL_VARS (tinsts, insts) st))
    end)
  rounds state


(* Guard for assumption-introducing operations (Obtain `where`, Suffices `if`,
   Branch cases): reject a proposition that refers to a free variable which is
   neither already fixed in the context nor introduced by this operation, before
   it is planted as a stray `Free` inside a hypothesis (which a later
   block-conclude `Proof_Context.export` would generalize → raw kernel
   `THM 0 ... generalize: variable free in assumptions`).  (Have is intentionally
   NOT guarded: it quantifies the free variables of its own statement.)

   `op_fixes` are the operation's own binders (Obtain variables / Suffices
   for_any), as `(binding, string option, mixfix)` triples.  We parse the
   propositions WITH those binders declared, via `Proof_Context.read_stmt` (the
   parser the real CONSIDER/SUFFICES uses), so the binders shadow any same-named
   goal variable and type inference matches the real operation.  A variable is a
   stray iff it is not fixed in that augmented context and not an `op_fixes`
   binder.  Each stray is then classified by `goal_params` — the names the
   current goal's leading binders would yield under `Intro`: a stray that IS a
   goal parameter only means the agent referred to it before running `Intro`
   (harmless but unintended — we point it at `Intro`); any other stray is a
   genuinely undeclared variable, i.e. a real bug in the statement.  In practice
   AoA's auto-Intro fixes the goal's leading binders before these ops run, so the
   goal-parameter branch is a defensive fallback; the genuinely-stray branch is
   the one the THM-0 bug actually exercises (a variable trapped in a
   comprehension / premise binder, which auto-Intro does NOT touch).

   Callers MUST pass `goal_intro_var_names` (leading-only) here, NOT the recursive
   `goal_binder_names` the term guard (`reject_undeclared_frees`) uses.  The
   goal-parameter branch's advice — "introduce it with Intro first" — only holds
   for a leading ∀/⋀ binder; a deeper binder (under ∃, a comprehension, …) cannot
   be reached by `Intro` at all, so it MUST fall through to the genuine/typo
   branch rather than be told to Intro something Intro cannot touch.  (The term
   guard has the opposite freedom — it passes goal-bound names through instead of
   advising — so it recurses; see `leading_intro_var_names` / `term_binder_names`
   for the full contrast.)

   This runs inside `Inner_Syntax_Error.guard`'s action thunk, which executes
   BEFORE the `marker_strings` reprobe; the `OPR_FAIL` we raise (not an ERROR)
   propagates unchanged.  `handle ERROR` covers a prop that does not parse in
   this pre-operation context (e.g. an op binder shadows a goal variable of a
   different type); the real operation then parses it in its own prepared
   context (after TRANSPARENT_INTRO') and plants or reports it itself. *)
fun reject_stray_assumption_frees opr_kind ctxt goal_params op_fixes prop_strs =
  let
    val strays =
      (let
         val ({propss, ...}, ctxt') =
             Proof_Context.read_stmt op_fixes (map (fn s => [(s, [])]) prop_strs) ctxt
       in
         fold (fold (fn t =>
                 fold (fn (nm, _) =>
                         if Variable.is_fixed ctxt' nm then I else insert (op =) nm)
                      (Term.add_frees t [])))
              propss []
         |> rev
       end)
      handle ERROR _ => []
    val (params, genuine) =
      List.partition (fn nm => member (op =) goal_params nm) strays
    fun listed names = commas (map quote names)
  in
    if null strays then ()
    else if not (null genuine) then
      raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
        undeclared_free_msg opr_kind "statement" genuine)
    else
      let val many = length params > 1
      in raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
           "This " ^ opr_kind ^ " refers to " ^ listed params ^ ", " ^
           (if many then "which are bound parameters" else "a bound parameter") ^
           " of the current goal. Introduce " ^ (if many then "them" else "it") ^
           " with Intro before referring to " ^ (if many then "them" else "it") ^ ".")
      end
  end

(* Reject an agent-authored statement that carries schematic variables.
   `Minilang.HAVE` itself supports them (it is built on
   `Specification.schematic_theorem_cmd`), but the AoA proof tree is not meant to
   carry schematic facts: `for_any` is the declared way to state a universally
   quantified lemma. Ask the state that HAVE just produced rather than
   re-parsing the statement strings — the freshly opened subgoal IS the
   statement, so this covers the conclusion and the premises at once, needs no
   guessing about parse modes / term bindings, and never mistakes a `?thesis`
   (long since expanded by then) for an authored schematic. *)
fun reject_schematic_goal opr_kind s =
  case #1 (Minilang.schematic_vars_of_goal false s) of
    [] => ()
  | vars =>
      let val names = map (Term.string_of_vname o #1) vars
          val many = length names > 1
      in raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
           "This " ^ opr_kind ^ " mentions the schematic variable" ^
           (if many then "s " else " ") ^ commas (map quote names) ^
           ". A " ^ opr_kind ^ " statement cannot have schematic variables. If " ^
           (if many then "they are" else "it is") ^
           " meant to be universally quantified, declare " ^
           (if many then "them" else "it") ^ " in `for_any` instead.")
      end

(*A schematic variable left in two or more of the subgoals a user operation
  derived: a sibling would commit the choice for another.  The built-in subgoal
  makers keep this invariant by probing and instantiating; a USER command
  carries no instantiation rounds, so it is checked and not repaired
  (docs/USER_OPERATIONS.md, section 4.1).*)
fun reject_shared_schematics name subgoals =
  let val vars_of = fn g =>
        map (Term.string_of_vname o #1) (Term.add_vars g []) @
        map (Term.string_of_vname o #1) (Term.add_tvars g [])
      val per_subgoal = map vars_of subgoals
      val shared = distinct (op =) (flat per_subgoal)
        |> filter (fn v => length (filter (fn vs => member (op =) vs v) per_subgoal) >= 2)
        |> sort string_ord
   in if null shared then ()
      else raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
        name ^ " left the schematic " ^
        (case shared of [v] => "variable " ^ v | vs => "variables " ^ commas vs) ^
        " in more than one of the subgoals it produced. A schematic variable may \
        \be left in at most one subgoal, so this step is rejected.")
  end

(* The conclusion may introduce more premises than the explicit assumes.
   Give those slots local names independent of the session's replay counter. *)
fun name_suffices_prems ctxt slots =
  let
    val reserved = Symtab.make_set (map_filter I slots)
    val facts = Proof_Context.facts_of ctxt
    fun fresh i =
      let val name = "suffices_premise" ^ string_of_int i
          val internal = Facts.intern facts name
      in
        if Symtab.defined reserved name orelse Minilang_Aux.variant_factname ctxt internal <> internal
        then fresh (i + 1)
        else (name, i + 1)
      end
    fun assign (SOME name) i = (name, i)
      | assign NONE i = fresh i
  in fst (fold_map assign slots 0) end

(*the concept premises CASE_SPLIT and INDUCT prove: a live run tries every one; a replay proves
  those recorded, none for a record without them*)
fun proving_concept_premises LIVE _ = NONE
  | proving_concept_premises REPLAY recorded = SOME (the_default [] recorded)

(*HAVE, or the HAVE of CONCEPT_IMPORT: operation is Minilang.HAVE or Minilang.HAVE_import*)
fun interpret_have counters operation (name, fixes, assumes, conclusion, auto_apply) s =
  let val prem_ctr = #prem_counter counters
      val counter_start = Synchronized.value prem_ctr
      val (named_assumes, final_counter) = fold_map (fn (name_opt, prop) => fn ctr =>
            let val (nm, ctr') = case name_opt of
                    SOME n => (n, ctr)
                  | NONE => ("premise" ^ string_of_int ctr, ctr + 1)
            in (((Binding.name nm, []), [(prop, [])]), ctr')
            end) assumes counter_start
      val _ = Synchronized.change prem_ctr (K final_counter)
      val attr_srcs = if auto_apply
            then [Token.make_src ("mini_auto_apply", Position.none) []]
            else []
      val fixes' = map (fn (n, T) => (Binding.name n, T, NoSyn)) fixes
      val shows = [((Binding.name name, attr_srcs), [(conclusion, [])])]
   in Inner_Syntax_Error.guard
        (fn () => Inner_Syntax_Error.marker_strings Syntax.read_prop
                    (Minilang.context_of s) (conclusion :: map snd assumes))
        (fn () => ( check_authored_props (Minilang.context_of s)
                      (map fst fixes) (conclusion :: map snd assumes)
                  ; let val s' = operation fixes' named_assumes shows s
                     in reject_schematic_goal "Have" s'; s' end ))
  end

fun interpret_recorded recorded (config as (_, _, counters, exec_mode)) cmd s =
  case cmd of
      SIMPLIFY (simp_facts_with_targets, use_system_simps, premise_names, simplify_goal, user_bindings_opt) =>
        let val ctxt = Minilang.context_of s
            (* Split facts into targeted and non-targeted *)
            val (targeted_entries, normal_facts) =
              fold_rev (fn (fact, SOME targets) => apfst (cons (fact, targets))
                         | (fact, NONE) => apsnd (cons fact))
                simp_facts_with_targets ([], [])
            val simp_thms = resolve_to_thms exec_mode ctxt normal_facts
            val targeted_thms =
              maps (fn (fact, targets) =>
                map (fn thm => (thm, targets))
                    (resolve_to_thms exec_mode ctxt [fact])
              ) targeted_entries
         in AUTO_SIMPLIFY counters simp_thms targeted_thms use_system_simps premise_names
                          simplify_goal user_bindings_opt s
        end
    | UNFOLD facts =>
        let val _ = if null facts
                    then error "You must specify at least one theorem to unfold"
                    else ()
            val ctxt = Minilang.context_of s
            val defs = resolve_to_thms exec_mode ctxt facts
        in Minilang.UNFOLD defs s
        end
    | WITNESS terms =>
        Minilang.CHOOSE terms s
    | RULE (facts, insts) =>
        with_resolved_refs exec_mode s facts (fn s' => fn refs =>
          apply_post_insts insts (Minilang.RULE refs [] s'))
    | TACTIC (name, args, facts, insts, recorded) =>
        with_resolved_refs exec_mode s facts (fn s' => fn refs =>
          let val ctxt = Minilang.context_of s'
              (* The tokens alone, no method expression: no combinators, no
                 nested text.  evaluate_runtime (inside APPLY'') resolves the
                 full name and runs the method's own argument parser, whose
                 errors reach the agent verbatim. *)
              val toks = lex_embedded ctxt (Input.string args)
              val text = Method.Source (Token.make_src (name, Position.none) toks)
              val timeout = Config.get ctxt Minilang.mini_single_cmd_timeout
                            |> Time.fromMilliseconds
              fun run limit () = Minilang.APPLY'' limit refs text s'
              (* The record caps a REPLAY only; LIVE always runs and measures
                 anew.  As for HAMMER's cached proof, the limits wrap the whole
                 operation and APPLY'' gets no timeout of its own: that one is
                 wall clock only, and it would override the cap's slack.  The
                 cap fires as an interrupt, passes through Minilang.apply
                 (whose handler catches only TIMEOUT) and becomes TIMEOUT in
                 Thread_CPU.apply's own frame, hence the handler here. *)
              val s'' =
                case (recorded, exec_mode) of
                  (SOME times, REPLAY) =>
                    (Thread_CPU.apply (embedded_replay_limits times) (run NONE) ()
                     handle Timeout.TIMEOUT _ =>
                       raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL, "Tactic replay timed out"))
                | _ =>
                    let val (time, s'') = Phi_Proof_Store.timing (run (SOME timeout)) ()
                        val _ = Minilang.get_reporter ()
                                  (Minilang.Internal (TACTIC_TIMES (Phi_Proof_Store.standard_time time)))
                    in s'' end
          in apply_post_insts insts s'' end)
    | CASE_SPLIT (target, vars, rule, no_simp, insts) =>
        let val case_split =
              (case proving_concept_premises exec_mode recorded of
                NONE => Minilang.CASE_SPLIT
              | SOME ns => Minilang.CASE_SPLIT_replay ns)
        in apply_post_insts insts (case_split (no_simp, ([[SOME target]], rule)) vars [] s) end
    | INDUCT (target, vars, arbitrary, gen_fact_refs, rule, no_simp, insts) =>
        let val ctxt = Minilang.context_of s
            val vs = map (fn Free nt => nt
                           | x => error ("The `arbitrary` argument must be variables, but (" ^
                                         string_of_term ctxt x ^ ") is given.")) arbitrary
            (* `gen_fact_refs` is the resolved icmd-level fact list
             * (`Facts.ref * Token.src list` — see the datatype at the
             * top of this file), produced by `check_command_i`'s call
             * to `read_fact`. We evaluate each one to thms via the
             * standard `Attrib.eval_thms`, which respects every
             * selector form Parse.thm accepts (`h`, `h(1)`, `h(2-4)`,
             * `h[attr]`) — index-selection is handled inside by
             * `Facts.interval`. `Facts.string_of_ref` round-trips the
             * ref back to the display string, so the binding we hand
             * to `update_tampered` matches what items-channel
             * rendering (via flatten_facts) would show. *)
            val named_insertion =
              map (fn (ref_, _) =>
                    let val name = Facts.string_of_ref ref_
                        val thms = Attrib.eval_thms ctxt [(ref_, [])]
                    in (name, thms) end)
                  gen_fact_refs
            val induct =
              (case proving_concept_premises exec_mode recorded of
                NONE => Minilang.INDUCT
              | SOME ns => Minilang.INDUCT_replay ns)
        in apply_post_insts insts
             (induct
                    (no_simp, ([[SOME (NONE, (target, false))]], (([vs], []), Option.map single rule))) vars
                    {using = [], insertion = named_insertion} s)
        end
    | NEXT_OR_END (lemmas, vars) =>
        with_resolved_override exec_mode s lemmas (fn s' => fn ovr =>
          Minilang.END_or_NXT vars ovr s')
    | NEXT (lemmas, vars) =>
        with_resolved_override exec_mode s lemmas (fn s' => fn ovr =>
          Minilang.NXT vars ovr s')
    | END lemmas =>
        with_resolved_override exec_mode s lemmas (fn s' => fn ovr =>
          Minilang.END ovr s')
    | CONCEPT_END lemmas =>
        with_resolved_override exec_mode s lemmas (fn s' => fn ovr =>
          Minilang.END_concept ovr s')
    | BRANCH branches =>
        let val brs = map (fn (SOME name, br) =>
                  ([], ([], [], [((Binding.name name, []), [(br, [])])]))
                | (NONE, _) => error "Branch case name is required"
              ) branches
        in Inner_Syntax_Error.guard
             (fn () => Inner_Syntax_Error.marker_strings Syntax.read_prop
                         (Minilang.context_of s) (map snd branches))
             (fn () => ( check_authored_props (Minilang.context_of s) [] (map snd branches)
                       ; reject_stray_assumption_frees "Branch"
                           (Minilang.context_of s) (goal_intro_var_names s)
                           [] (map snd branches)  (* Branch fixes no variables *)
                       ; Minilang.CONSIDER brs s ))
        end
    | HAVE data => interpret_have counters Minilang.HAVE data s
    | CONCEPT_IMPORT (required, HAVE data) =>
        interpret_have counters (Minilang.HAVE_import required) data s
    | CONCEPT_IMPORT _ => error "BUG: `CONCEPT_IMPORT` wraps a command other than `HAVE`."
    | SUFFICES (fixes, assumes, conclusion) =>
        let val prem_ctr = #prem_counter counters
            val counter_start = Synchronized.value prem_ctr
            val (named_assumes, final_counter) = fold_map (fn (name_opt, prop) => fn ctr =>
                  let val (nm, ctr') = case name_opt of
                          SOME n => (n, ctr)
                        | NONE => ("premise" ^ string_of_int ctr, ctr + 1)
                  in (((Binding.name nm, []), [(prop, [])]), ctr')
                  end) assumes counter_start
            val _ = Synchronized.change prem_ctr (K final_counter)
            val fixes' = map (fn (n, T) => (Binding.name n, T, NoSyn)) fixes
            val shows = [((Binding.empty, []), [(conclusion, [])])]
         in Inner_Syntax_Error.guard
              (fn () => Inner_Syntax_Error.marker_strings Syntax.read_prop
                          (Minilang.context_of s) (conclusion :: map snd assumes))
              (fn () => ( check_authored_props (Minilang.context_of s)
                            (map fst fixes) (conclusion :: map snd assumes)
                        ; reject_stray_assumption_frees "Suffices"
                            (Minilang.context_of s) (goal_intro_var_names s) fixes'
                            (conclusion :: map snd assumes)
                        ; Minilang.SUFFICES_named name_suffices_prems fixes' named_assumes shows s ))
        end
    | OBTAIN (vars, constraints) =>
        let val named_constraints = map (fn (SOME name, goal) =>
                  ((Binding.name name, []), [(goal, [])])
                | (NONE, _) => error "Obtain constraint name is required"
              ) constraints
            val arg = [(map (fn (v,T) => (Binding.name v, T, NoSyn)) vars,
                       ([], [], named_constraints))]
        in Inner_Syntax_Error.guard
             (fn () => Inner_Syntax_Error.marker_strings Syntax.read_prop
                         (Minilang.context_of s) (map snd constraints))
             (fn () => ( check_authored_props (Minilang.context_of s) (map fst vars) (map snd constraints)
                       ; reject_stray_assumption_frees "Obtain"
                           (Minilang.context_of s) (goal_intro_var_names s)
                           (map (fn (v,T) => (Binding.name v, T, NoSyn)) vars)
                           (map snd constraints)
                       ; Minilang.CONSIDER arg s ))
        end
    | SORRY_NEXT vars =>
        Minilang.SORRY_NEXT vars s
    | SORRY_END_ALL vars =>
        Minilang.SORRY_END_ALL vars s
    | SORRY_ONLY =>
        Minilang.SORRY_ONLY s
    | HAMMER (facts, timeout, cached_proof) =>
        let
          val ctxt0 = Minilang.context_of s
          val (ctxt_r, ovr) = resolve_to_override exec_mode ctxt0 facts
          (*The search and the replay of its record cut a cycle of the simplifier; the state
            they give has ctxt_r's setting back*)
          val s_resolved = Minilang.map_context (K (put_loop_detection "skip" ctxt_r)) s

          fun hammer_live () = (
            Timeout.apply (Time.fromSeconds 1200) (fn () =>
              let val improved_SH = Config.get ctxt_r Minilang.mini_use_improved_SH
                  val override' = if improved_SH then ovr
                                  else Sledgehammer_Fact.no_fact_override
                  (*Sync is load-bearing: this is where auto_raw's semantics
                    lived, and the handler below reads the raw Auto_Fail to build
                    the agent-facing message.  An Async mode would compose the
                    failure into an ERROR and change what the agent sees.*)
                  val prover = fn id => fn ctxt => fn goal =>
                        Phi_Sledgehammer_Solver.auto
                          {improved = improved_SH,
                           async_mode = Phi_Sledgehammer_Solver.Sync,
                           fact_override = override', proof_id = id,
                           timeout = SOME (Time.fromSeconds timeout),
                           read_store = NONE, write_store = NONE}
                          ctxt goal
                        |> apfst Future.join
              in Minilang.HAMMER prover s_resolved
              end) ()
            handle Timeout.TIMEOUT _ =>
              raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
                "Automatic proof timed out (20 min). The goal is non-trivial and a step-by-step proof is required.")
                 | Phi_Sledgehammer_Solver.Auto_Fail reason =>
              let val msg = case reason
                    (*This one says the opposite of the other two: the prover broke, the
                      goal is fine.  Without it the payload the constructor exists to
                      carry is dropped and a misconfiguration reads as a hard goal.*)
                    of Phi_Sledgehammer_Solver.Internal_Failure m =>
                         "The automatic prover failed internally; this is not a property of the goal:\n  " ^
                         m ^
                         "\nDecomposing the goal will not help -- every part will fail the same way. \
                         \This is more likely a bug than a hard goal: report it to the user rather \
                         \than working around it."
                     | Phi_Sledgehammer_Solver.Subgoal_Fail sub =>
                         "Automatic proof fails on the subgoal:\n  " ^
                         string_of_term ctxt_r sub ^
                         "\nThe goal is non-trivial and a step-by-step proof is required."
                     | _ => "Automatic proof fails. The goal is non-trivial and a step-by-step proof is required."
              in raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL, msg)
              end
                 | Minilang.OPR_FAIL (Minilang.PROOF_FAIL, _) =>
              raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
                "Automatic proof fails. The goal is non-trivial and a step-by-step proof is required."))

          (* APPLY also succeeds on partial progress. Its first Goals reports
             exactly the replacements for the selected goal, before maintain
             advances the enclosing block. Publish nothing on a failed probe:
             LIVE must search from s_resolved, REPLAY must fail. *)
          fun try_cached_apply (prf, times) =
            let
              val apply_method = Minilang.APPLY NONE [] (read_method_text ctxt_r prf)
              val (s', msgs) = Minilang.record_reporter
                (Thread_CPU.apply (embedded_replay_limits times) apply_method) s_resolved
              val report = Minilang.get_reporter ()
            in
              (case get_first (fn Minilang.Goals gs => SOME gs | _ => NONE) msgs of
                SOME [] =>
                  (List.app report msgs;
                   report (Minilang.Internal (Minilang.SH_PRF (prf, times)));
                   s')
              | _ => raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
                  "Cached proof did not close the selected goal"))
            end

        in
          (case (cached_proof, exec_mode) of
            (SOME (prf, times), _) =>
              if prf = "" then
                (case exec_mode of
                   LIVE => hammer_live ()
                 | REPLAY => raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
                     "Cached proof is empty (classical automation) and replay mode forbids sledgehammer"))
              else
                (\<^try>\<open>try_cached_apply (prf, times)
                  catch exn => (fn () =>
                   case exec_mode of
                     LIVE => hammer_live ()
                   | REPLAY => raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
                       "Cached proof replay failed: " ^ Runtime.exn_message exn)
                   ) ()\<close>)
          | (NONE, LIVE) => hammer_live ()
          | (NONE, REPLAY) =>
              raise Minilang.OPR_FAIL (Minilang.PROOF_FAIL,
                "No cached proof available and replay mode forbids sledgehammer"))
          |> Minilang.map_context (restore_loop_detection ctxt_r)
        end
    | INTRO (opt_bindings, allow_fallback) =>
        #2 (AUTO_INTRO counters opt_bindings allow_fallback s)
    | SPLIT_CONJS => AUTO_SPLIT_CONJS s
    | SPLIT_CONJS2 => AUTO_SPLIT_CONJS2 s
    | INST_GOAL_VARS pairs => apply_post_insts [pairs] s
    | SPECIALIZE (name, rule_fact, insts, discharge_facts) =>
        let val ctxt = Minilang.context_of s
            val rule_thms = resolve_to_thms exec_mode ctxt [rule_fact]
            (* As in resolve_to_thms, evaluate groups in the final context,
               keeping each skipped premise as one slot. *)
            fun resolve NONE = pair NONE
              | resolve (SOME fact) = apfst SOME o pre_resolve_fact exec_mode fact
            val (refs, fact_ctxt) = fold_map resolve discharge_facts ctxt
            fun expand NONE = [NONE]
              | expand (SOME fref) = map SOME (Attrib.eval_thms fact_ctxt [fref])
            val discharge_thms = maps expand refs
            val insts' = map (fn (n, tm) =>
              if String.isPrefix "?" n then
                case Lexicon.read_variable n of
                  SOME xi => (Minilang_Aux.VN_IndexName xi, tm)
                | NONE => raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
                            "Specialize: cannot parse variable name " ^ quote n)
              else (Minilang_Aux.VN_Name n, tm)) insts
            val facts_before = Minilang.get_local_facts s
            val s' = Minilang.SPECIALIZE_slots (SOME name) rule_thms (insts', []) discharge_thms s
                     handle ERROR msg => raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
                               RPC_Pretty.trim_markup msg)
            val facts_after = Minilang.get_local_facts s'
            val ctxt' = Minilang.context_of s'
            (* Compute newly introduced facts as (fact_name, pretty_expression) pairs *)
            val new_facts = filter (fn (n, _) =>
                  not (exists (fn (n', _) => n = n') facts_before)) facts_after
            val result = map (fn (n, t) => (n, string_of_term ctxt' t)) new_facts
            val _ = Minilang.get_reporter ()
                      (Minilang.Internal (SPECIALIZE_RESULT result))
        in s'
        end
    | CHAINING (name_opt, facts) =>
        with_resolved_refs exec_mode s facts (fn s' => fn refs =>
          let val ctxt' = Minilang.context_of s'
              val thms = maps (Attrib.eval_thms ctxt' o single) refs
              val facts_before = Minilang.get_local_facts s'
              val s'' = Minilang.CHAINING name_opt thms s'
              val facts_after = Minilang.get_local_facts s''
              val new_facts = filter (fn (n, _) =>
                    not (exists (fn (n', _) => n = n') facts_before)) facts_after
              val ctxt'' = Minilang.context_of s''
              val result = map (fn (n, t) => (n, string_of_term ctxt'' t)) new_facts
              val _ = Minilang.get_reporter ()
                        (Minilang.Internal (SPECIALIZE_RESULT result))
           in s''
          end)
    | DEFINE (name, ty_opt, equations, metric) =>
        let
          val decls : (binding * string option * mixfix) list =
            [(Binding.name name, ty_opt, NoSyn)]
          val specs : Specification.multi_specs_cmd =
            map (fn eq => ((Binding.empty_atts, eq), [], [])) equations
          val ctxt0 = Minilang.context_of s
          (* equations + optional type string are agent-supplied; on a parse
             failure re-probe them positioned for a 【 】 marker (M3). *)
          fun reprobe () =
            case Inner_Syntax_Error.marker_strings Syntax.read_prop ctxt0 equations of
              SOME m => SOME m
            | NONE => Inner_Syntax_Error.marker_strings Syntax.read_typ ctxt0 (the_list ty_opt)
          (* A nullary constant (head applied to no arguments, e.g.
             `P = 5`) cannot go through the function/fun package — it
             rejects an argument-free LHS with "Function has no
             arguments". Route such definitions through the plain Isar
             `define` command instead; all other (function-style)
             definitions keep going through FUN'' unchanged.

             The defined head's type is reported back (via DEFINE_RESULT)
             so the Python side can update Define._fixed_vars_at_me /
             _after_me even when the user omitted the type field. BOTH
             paths read the freshly-fixed head out of the resulting
             context. Do NOT use Function_Common.import_last_function for
             this: it returns the *last function in the ambient context*,
             which — on the define path always, and on the FUN path
             whenever the pat-completeness proof was deferred — is some
             unrelated leftover. *)
          (* NB: DEFINE equations reference the not-yet-declared head, so they
             cannot be parsed as standalone props in ctxt0 — the agent hint
             const-check (which re-parses) is therefore NOT applied here. *)
          val (s', ty_str) = Inner_Syntax_Error.guard reprobe (fn () =>
            if Minilang.is_nullary_def_cmd decls specs ctxt0
            then
              let
                val defs : (Attrib.binding * (string * string list) list) list =
                  map (fn eq => (Binding.empty_atts, [(eq, [])])) equations
                val s' = Minilang.DEFINE'' decls defs [] s
                val ctxt' = Minilang.context_of s'
                val ty_str =
                  case try (Syntax.read_term ctxt') name of
                    SOME t => string_of_type ctxt' (fastype_of t)
                  | NONE => the_default "?" ty_opt
              in (s', ty_str) end
            else
              let
                val s' = Minilang.FUN'' decls specs
                           {metric = metric, open_on_fail = true} s
                val ctxt' = Minilang.context_of s'
                (* NOT import_last_function: on the deferred branch FUN''
                   returns a context in which add_function_data has not run
                   yet, so it yields an UNRELATED leftover function.  The
                   defined head is a fixed Free in that context on BOTH
                   branches, so look it up directly. *)
                val ty_str =
                  case Variable.lookup_fixed ctxt' name of
                    SOME x => (case Variable.default_type ctxt' x of
                                 SOME T => string_of_type ctxt' T
                               | NONE => the_default "?" ty_opt)
                  | NONE => the_default "?" ty_opt
              in (s', ty_str) end)
          val _ = Minilang.get_reporter ()
                    (Minilang.Internal (DEFINE_RESULT (name, ty_str)))
        in s' end
    | BIND_CASE name => Minilang.BIND_CASE name s
    | SKIP => s
    | CONTRADICTION hyp_name =>
        let
          val st = Minilang.leading_proof_sequent_of s
          val goal = Logic.strip_imp_concl (Thm.major_prem_of st)
          val is_neg = (case goal of
              Const(\<^const_name>\<open>Trueprop\<close>, _) $
                (Const(\<^const_name>\<open>Not\<close>, _) $ _) => true
            | _ => false)
          val rule_name = if is_neg then "notI" else "ccontr"
          val rule_ref = (Facts.Named ((rule_name, Position.none), NONE), [])
          val s' = Minilang.RULE [rule_ref] [] s
          val ((params', facts'), s'') =
                Minilang.INTRO Minilang.SINGLE_GOAL NONE
                               NONE (SOME [SOME hyp_name]) s'
          val ctxt'' = Minilang.context_of s''
          val var_bindings = map (fn (name, ty) =>
                {internal_name = name, external_name = name,
                 typ_pretty = string_of_type ctxt'' ty}) params'
          val prem_bindings = map (fn (name, prop) =>
                {internal_term = prop, external_name = name,
                 pretty = string_of_term ctxt'' prop}) facts'
          val _ = Minilang.get_reporter ()
                    (Minilang.Internal (INTRO_BINDINGS {
                        missing = ([], []),
                        auto_introduced = ([], []),
                        final = (var_bindings, prem_bindings)
                    }))
        in s'' end
    | SETUP_REWRITING (name, for_any, conditions, redex, residue) =>
        let
          val ctxt = Minilang.context_of s

          (* Prepare and fix for_any variables — follow Specification.prep_decls pattern:
             read_var parses type strings and declares constraints, add_fixes fixes them *)
          val raw_vars = map (fn (n, T) => (Binding.name n, T, NoSyn)) for_any
          val (vars, vars_ctxt) = fold_map Proof_Context.read_var raw_vars ctxt
          val (_, fixes_ctxt) = Proof_Context.add_fixes vars vars_ctxt

          (* Parse ALL terms together for consistent type inference *)
          val cond_strs = map snd conditions
          val (redex_term :: residue_term :: cond_terms_raw) =
                read_terms fixes_ctxt (redex :: residue :: cond_strs)
          (* Agent Hint Registry: redex/residue/conditions are agent-authored and
             already parsed here with for_any fixed, so scan them directly. *)
          val _ = List.app (Agent_Hint.check_term fixes_ctxt)
                    (redex_term :: residue_term :: cond_terms_raw)

          (* Wrap boolean conditions in Trueprop; leave prop-typed ones as-is *)
          val cond_terms = map (fn t =>
                case fastype_of t of
                  \<^Type>\<open>bool\<close> => HOLogic.mk_Trueprop t
                | _ => t) cond_terms_raw

          val equation = HOLogic.mk_Trueprop (HOLogic.mk_eq (redex_term, residue_term))

          (* Looping check — before calling HAVE'', from parsed terms directly *)
          val meta_eq_prop = Logic.mk_equals (redex_term, residue_term)
          val may_loop = Looping_Simp.simp_rule_may_loop
                {only_check_local = true, ignore_cond = true, local_ignore_cond = true,
                 schematize_local_frees = false}
                fixes_ctxt meta_eq_prop
          val _ = if may_loop then
                    Minilang.get_reporter ()
                      (Minilang.Internal SETUP_REWRITING_MAY_LOOP)
                  else ()

          (* Build named assumes from parsed conditions *)
          val prem_ctr = #prem_counter counters
          val counter_start = Synchronized.value prem_ctr
          val (named_assumes, final_counter) =
            fold_map (fn ((name_opt, _), cond_term) => fn ctr =>
                let val (nm, ctr') = case name_opt of
                        SOME n => (n, ctr)
                      | NONE => ("premise" ^ string_of_int ctr, ctr + 1)
                in (((Binding.name nm, []), [(cond_term, [])]), ctr')
                end) (conditions ~~ cond_terms) counter_start
          val _ = Synchronized.change prem_ctr (K final_counter)

          val fixes' = vars
          val attr_srcs = [Token.make_src (\<^unchecked_name>\<open>Minilang_AoA.mini_auto_apply\<close>, Position.none) []]
          val shows = [((Binding.name name, attr_srcs), [(equation, [])])]
          val s' = Minilang.HAVE'' fixes' named_assumes shows s
          (* Same AoA policy as the HAVE branch: `read_terms` turns an authored
             `?x` in the redex/residue into a real Var, and `HAVE''` is the very
             `gen_HAVE'` that supports them -- so without this the agent could
             smuggle a schematic rewrite rule in through SetupRewriting. *)
          val _ = reject_schematic_goal "SetupRewriting" s'
        in s' end
    | COMPUTE (name, term) =>
        let val facts_before = Minilang.get_local_facts s
            (*a cycle of the simplifier is cut, the rest simplified for the evaluation*)
            val s' = Minilang.COMPUTE (put_loop_detection "skip") name term s
            val ctxt' = Minilang.context_of s'
            val facts_after = Minilang.get_local_facts s'
            val new_facts = filter (fn (n, _) =>
                  not (exists (fn (n', _) => n = n') facts_before)) facts_after
            val _ = case new_facts of
                  [(rn, rt)] => Minilang.get_reporter ()
                                  (Minilang.Internal (COMPUTE_RESULT (rn, string_of_term ctxt' rt)))
                | _ => ()
        in s' end
    | INTERPRET (qualifier, locale, insts) =>
        let val ctxt = Minilang.context_of s
            (* Build the locale expression `<qualifier>: <locale> [where p = <v> and ...]`
               and hand it to the kernel directly.

               We deliberately do NOT rebuild a Minilang *command* string and run it
               through `parse_cmds`: that dispatches on the head keyword through the
               CMDS table to `OPEN_MODULE_CMD`, which is pinned to the legacy
               `auto_unfold_locale=false` entry -- the agent would silently get the
               single opaque predicate instead of the unfolded leaf assumptions, with
               no error at build or run time.

               Every instantiation value is cartouche-wrapped: inside a locale
               expression, `where p = v` reads `v` with `Parse.term`, which consumes
               exactly ONE outer token.  A type-annotated literal such as `(0::int)`
               is several tokens and would not parse bare. *)
            val where_clause =
              if null insts then ""
              else " where " ^
                   space_implode " and "
                     (map (fn (n, v) => n ^ " = " ^ Symbol.open_ ^ v ^ Symbol.close) insts)
            val src = qualifier ^ ": " ^ locale ^ where_clause
            val expr =
              Token.explode (Thy_Header.get_keywords' ctxt) Position.none src
              |> filter Token.is_proper
              |> Scan.error (Scan.finite Token.stopper
                   (Parse.!!! (Parse_Spec.locale_expression --| Scan.ahead Parse.eof)))
              |> #1
         in Minilang.OPEN_MODULE'' {auto_unfold_locale=true} expr s
        end
    | USER (name, arg) =>
        let val reg = MiniLang_Agent_Plugin.the_operation (Proof_Context.theory_of (Minilang.context_of s)) name
            val (s', msgs) = Minilang.record_reporter (#run (#operation reg) config arg) s
            val derived = Minilang.derived_subgoals_of s s' msgs
            val _ = reject_shared_schematics name derived
            (*what the run reported, its Goals replaced by the one Goals of the
              derived subgoals: the boundary the agent sees*)
            val report = Minilang.get_reporter ()
            val _ = List.app (fn Minilang.Goals _ => () | m => report m) msgs
            val _ = report (Minilang.Goals derived)
         in s' end
    | CONCEPT_PREMISES (ns, cmd' as CASE_SPLIT _) => interpret_recorded (SOME ns) config cmd' s
    | CONCEPT_PREMISES (ns, cmd' as INDUCT _) => interpret_recorded (SOME ns) config cmd' s
    | CONCEPT_PREMISES _ =>
        error "BUG: `CONCEPT_PREMISES` wraps a command other than `CASE_SPLIT` or `INDUCT`."

val interpret_i = interpret_recorded NONE

local
val keywords = Thy_Header.get_keywords @{theory Pure}

(* Qualified fact names whose first segment is numeric -- e.g. "1.IH"
   from `nat_less_induct`'s `Rule_Cases.extract_case` -- tokenize as
   three separate tokens [Nat "1", ".", Ident "IH"] (scan_longid needs
   both segments to be identifiers), so Parse.thm consumes only "1"
   and leaves ".IH" unconsumed. Fold such <Nat> "." <seg> ("." <seg>)*
   runs into a single Str token so Parse.thm's name-position path
   accepts them, while attribute [...] and selector (...) groups after
   the name remain untouched. *)
fun merge_qualified_nat_names toks =
  let
    fun is_dot t = Token.content_of t = "."
    fun is_name_seg t = member (op =)
          [Token.Ident, Token.Long_Ident, Token.Nat] (Token.kind_of t)
    fun scan (acc, t :: u :: rest) =
          if is_dot t andalso is_name_seg u
          then scan (acc ^ "." ^ Token.content_of u, rest)
          else (acc, t :: u :: rest)
      | scan (acc, rest) = (acc, rest)
    fun walk (t :: u :: rest) =
          if Token.kind_of t = Token.Nat andalso is_dot u
          then
            let val (name, rest') = scan (Token.content_of t, u :: rest)
             in Token.make_string (name, Token.pos_of t) :: walk rest' end
          else t :: walk (u :: rest)
      | walk xs = xs
  in walk toks end

fun read_fact src =
  let val symbols = Input.source_explode (Input.string src)
      val toks = Token.tokenize keywords {strict = true} symbols
              |> filter Token.is_proper
              |> merge_qualified_nat_names
   in case Scan.read Token.stopper Parse.thm toks
        of SOME fact => fact
         | NONE => error ("Cannot parse \"" ^ src ^ "\" as a fact reference")
  end

fun read_thms ctxt src =
  let val fact = read_fact src
   in Attrib.eval_thms ctxt [fact]
  end

fun chk_single _ _ [x] = x
  | chk_single ctxt rule lst = error ("Expect exact one rule but \"" ^ the rule
        ^ "\" refers to the following facts:\n"
        ^ String.concat (map (fn th => "- " ^ string_of_thm ctxt th ^ "\n") lst)
        ^ "You may select the i-th rule by using \"" ^ the rule ^ "(i)\".")

fun check_extended_fact _ ctxt (FactByName name) =
      let val fact = read_fact name
          val _ = Agent_Hint.check_fact_refs ctxt [fact]
      in FactByName fact end
  | check_extended_fact s ctxt (FactInTime (assigned_name, stmt, recorded)) =
      let val t = read_prop_schematic ctxt stmt
          val _ = Agent_Hint.check_term ctxt t
          (* Guard (as Witness/Induction/Instantiation do): reject undeclared
             frees in a PIT statement. Essential now that read_prop_schematic
             allows ?x: otherwise import_terms (pre_resolve_fact) would fix a
             schematic ?a onto a same-named undeclared free, silently registering
             a different (often vacuous) lemma than the agent authored. *)
          val _ = reject_undeclared_frees "Prove-in-time" "fact statement" s [t]
      in FactInTime (assigned_name, t, recorded) end

in

val read_thms = read_thms
fun read_single_rule ctxt src = chk_single ctxt (SOME src) (read_thms ctxt src)

fun check_command_i s (SIMPLIFY (facts_with_targets, use_sys, prems, simp_goal, bindings_opt)) =
      let val ctxt = Minilang.context_of s
      (* NB: only the agent-authored `fact` is hint-scanned (via check_extended_fact).
         `targets` are NOT scanned: they are goal/premise subterms the agent selects
         BY INDEX (Interaction_SelectRewriteTargets → find_matching_subterms over the
         goal), not authored terms — scanning them would falsely reject a legitimate
         Simplify whenever a reject-hinted const already occurs in the goal. *)
      in SIMPLIFY (map (fn (fact, targets) => (check_extended_fact s ctxt fact, targets)) facts_with_targets,
                   use_sys, prems, simp_goal, bindings_opt) end
  | check_command_i s (RULE (facts, insts)) =
      let val ctxt = Minilang.context_of s
      in RULE (map (check_extended_fact s ctxt) facts, insts) (*insts: parsed at interpret time*) end
  | check_command_i s (TACTIC (name, args, facts, insts, recorded)) =
      (* No whitelist check here: Python checks it at parse time on every
         driver (Tactic.gen_single), and a REPLAY must accept any recorded
         TACTIC.  `args` is not hint-scanned: the method's own parser reads
         it at interpret time, and Isabelle marks a token's Fact/Term value
         only for some argument forms (`of`, `where`, `rule_tac` read their
         strings late), so a scan would cover it only in part. *)
      let val ctxt = Minilang.context_of s
      in TACTIC (name, args, map (check_extended_fact s ctxt) facts, insts, recorded) end
  | check_command_i s (UNFOLD facts) =
      let val ctxt = Minilang.context_of s
      in UNFOLD (map (check_extended_fact s ctxt) facts) end
  | check_command_i s (WITNESS terms) =
      let val ctxt = Minilang.context_of s
          val typs = get_witness_types s
          val num_typs = length typs
          val num_terms = length terms
          (* Allow partial instantiation: witnesses (left-to-right) may be fewer
             than the leading existentials; any un-witnessed suffix is left as a
             residual existential goal for a later Witness step. This gate rejects
             only a non-existential goal and more witnesses than quantifiers;
             num_terms = 0 is a harmless no-op here (the empty list is rejected
             upstream by the Python Witness validator). *)
          val _ = if num_typs = 0 then
                    raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
                      "The proof goal is not led by an existential quantification")
                  else if num_terms > num_typs then
                    raise Minilang.OPR_FAIL (Minilang.INVALID_OPR, String.concat [
                      "Too many witness terms: the goal has ",
                      string_of_int num_typs,
                      " leading existential quantifier",
                      if num_typs = 1 then "" else "s",
                      " but ",
                      string_of_int num_terms,
                      " were provided"
                    ])
                  else ()
          val typed_terms = ListPair.zip (typs, terms)
          val ws = read_terms_with_type ctxt typed_terms
          (* Reject a witness that introduces an undeclared free variable.  Unlike
             the assumption-introducing ops, a witness is substituted into the goal
             *conclusion* (not planted as a hypothesis), so this cannot trigger the
             THM-0 generalize bug — it is a fail-fast typo guard: a stray free would
             otherwise leave a silently-unprovable residual goal.  (Schematic `?x`
             witnesses are rejected upstream by `read_terms_with_type` — see
             `rewrite_term_read_error` — so they need no check here.) *)
          val _ = reject_undeclared_frees "Witness" "witness term" s ws
          val _ = List.app (Agent_Hint.check_term ctxt) ws
       in WITNESS ws
      end
  | check_command_i s (CASE_SPLIT (target, vars, rule, no_simp, insts)) =
      let val ctxt = Minilang.context_of s
          val rule' = Option.map (read_single_rule ctxt) rule
          val _ = Agent_Hint.check_thms ctxt (the_list rule')
          val target' = read_term ctxt target
          val _ = Agent_Hint.check_term ctxt target'
          val _ = reject_undeclared_frees "CaseSplit" "case-split target" s [target']
       in CASE_SPLIT (target', vars, rule', no_simp, insts) (*insts: parsed at interpret time*)
      end
  | check_command_i s (INDUCT (target, vars, arbitrary, gen_fact_names, rule, no_simp, insts)) =
      let val ctxt = Minilang.context_of s
          val (target' :: arbitrary') = read_terms ctxt (target :: arbitrary)
          val _ = List.app (Agent_Hint.check_term ctxt) (target' :: arbitrary')
          val _ = reject_undeclared_frees "Induction" "induction target" s [target']
          val _ = reject_undeclared_frees "Induction"
                    "generalized (arbitrary) variables" s arbitrary'
          val rule' = Option.map (read_single_rule ctxt) rule
          val _ = Agent_Hint.check_thms ctxt (the_list rule')
          (* Parse each facts_to_generalize name string into a
           * Facts.ref (via the standard Parse.thm path). Supports
           * `h`, `h(i)`, `h(i-j)`, `h[attr]`. Defensive "local."
           * strip matches items-channel naming. *)
          val gen_fact_refs =
            map (read_fact o Minilang_Aux.simp_fact_name') gen_fact_names
          val _ = Agent_Hint.check_fact_refs ctxt gen_fact_refs
       in INDUCT (target', vars, arbitrary', gen_fact_refs, rule', no_simp, insts) (*insts: parsed at interpret time*)
      end
  | check_command_i s (NEXT_OR_END (facts, vars)) =
      let val ctxt = Minilang.context_of s
      in NEXT_OR_END (map (check_extended_fact s ctxt) facts, vars) end
  | check_command_i s (NEXT (facts, vars)) =
      let val ctxt = Minilang.context_of s
      in NEXT (map (check_extended_fact s ctxt) facts, vars) end
  | check_command_i s (END facts) =
      let val ctxt = Minilang.context_of s
      in END (map (check_extended_fact s ctxt) facts) end
  | check_command_i s (CONCEPT_END facts) =
      let val ctxt = Minilang.context_of s
      in CONCEPT_END (map (check_extended_fact s ctxt) facts) end
  | check_command_i _ (BRANCH brs) = BRANCH brs (*name_opt * string passthrough*)
  | check_command_i _ (HAVE data) = HAVE data
  | check_command_i _ (SUFFICES data) = SUFFICES data
  | check_command_i _ (OBTAIN vc) = OBTAIN vc (*name_opt * string passthrough*)
  | check_command_i _ (SORRY_NEXT vars) = SORRY_NEXT vars
  | check_command_i _ (SORRY_END_ALL vars) = SORRY_END_ALL vars
  | check_command_i _ SORRY_ONLY = SORRY_ONLY
  | check_command_i s (HAMMER (facts, timeout, cached_proof)) =
      let val ctxt = Minilang.context_of s
      in HAMMER (map (check_extended_fact s ctxt) facts, timeout, cached_proof) end
  | check_command_i _ (INTRO opt_bindings) = INTRO opt_bindings
  | check_command_i _ SPLIT_CONJS = SPLIT_CONJS
  | check_command_i _ SPLIT_CONJS2 = SPLIT_CONJS2
  | check_command_i _ (INST_GOAL_VARS pairs) = INST_GOAL_VARS pairs
      (*plain-string payload; parsed at interpret time by apply_post_insts*)
  | check_command_i s (CONCEPT_PREMISES (ns, cmd)) = CONCEPT_PREMISES (ns, check_command_i s cmd)
  | check_command_i s (CONCEPT_IMPORT (required, cmd)) =
      CONCEPT_IMPORT (required, check_command_i s cmd)
  | check_command_i s (SPECIALIZE (name, rule_fact, insts, discharge_facts)) =
      let val ctxt = Minilang.context_of s
          val (names, raws) = ListPair.unzip insts
          val terms = read_terms ctxt raws
          val _ = List.app (Agent_Hint.check_term ctxt) terms
          val _ = reject_undeclared_frees "Instantiation" "instantiation value" s terms
      in SPECIALIZE (name,
                     check_extended_fact s ctxt rule_fact,
                     names ~~ terms,
                     map (Option.map (check_extended_fact s ctxt)) discharge_facts)
      end
  | check_command_i s (CHAINING (name_opt, facts)) =
      let val ctxt = Minilang.context_of s
      in CHAINING (name_opt, map (check_extended_fact s ctxt) facts) end
  | check_command_i _ (DEFINE d) = DEFINE d
    (* strings passthrough — Minilang.FUN'' parses them internally *)
  | check_command_i _ (BIND_CASE name) =
      (case read_fact name of
         (Facts.Named ((n, _), NONE), []) =>
           if n = name andalso not (Long_Name.is_qualified n) then BIND_CASE n
           else error "Expected a simple case premise name"
       | _ => error "Expected a case premise name without selectors or attributes")
  | check_command_i _ SKIP = SKIP
  | check_command_i _ (CONTRADICTION hyp) = CONTRADICTION hyp
  | check_command_i _ (SETUP_REWRITING data) = SETUP_REWRITING data
  | check_command_i _ (INTERPRET data) = INTERPRET data
    (* strings passthrough — the parameter terms are read by Isabelle's
       locale-expression parser inside `interpret_i` *)
  | check_command_i s (COMPUTE (name, raw_term)) =
      let val ctxt = Minilang.context_of s
          val term = read_term ctxt raw_term
          val _ = Agent_Hint.check_term ctxt term
          (* Enumerate exactly which atoms make the term non-ground, so the
             agent can spot e.g. a free variable that merely *looks* like a
             type (an induction case var named `nat` reads as `nat :: nat`). *)
          val _ =
            if Ground_Eval.is_ground term then ()
            else
              let
                fun bullet line = "\n  - " ^ line
                val free_lines =
                  map (fn (n, T) =>
                        bullet ("free variable: "
                                ^ string_of_term ctxt (Free (n, T))
                                ^ " :: " ^ string_of_type ctxt T))
                      (Term.add_frees term [])
                val var_lines =
                  map (fn (ni, T) =>
                        bullet ("schematic variable: "
                                ^ string_of_term ctxt (Var (ni, T))
                                ^ " :: " ^ string_of_type ctxt T))
                      (Term.add_vars term [])
                val tfree_lines =
                  map (fn (n, S) =>
                        bullet ("free type variable: "
                                ^ string_of_type ctxt (TFree (n, S))))
                      (Term.add_tfrees term [])
                val tvar_lines =
                  map (fn (ni, S) =>
                        bullet ("schematic type variable: "
                                ^ string_of_type ctxt (TVar (ni, S))))
                      (Term.add_tvars term [])
              in raise Minilang.OPR_FAIL (Minilang.INVALID_OPR,
                   String.concat (
                     ["Compute requires a fully concrete ground term, but `",
                      string_of_term ctxt term,
                      "` contains the following free or schematic variables:"]
                     @ free_lines @ var_lines @ tfree_lines @ tvar_lines))
              end
      in COMPUTE (name, term)
      end
  | check_command_i _ (USER x) = USER x

fun check_command s x = check_command_i s x
    handle ERROR msg => raise Minilang.OPR_FAIL (Minilang.TERMLANG, msg)

end

fun interpret cfg xcmd state =
  let val icmd = check_command state xcmd
   in interpret_i cfg icmd state
  end

(* Register `auto_apply_attrib` under the name `mini_auto_apply` so that the
   HAVE branch (and any other operation that wants the same treatment) can
   reference it via a Token.src when emitting binding attributes to Minilang
   operations that pass through `Attrib.attribute_cmd` at note-time. *)
val _ = Theory.setup
  (Attrib.setup \<^binding>\<open>mini_auto_apply\<close>
     (Scan.succeed auto_apply_attrib)
     "classify a proven fact and register it into the applicable automatic \
     \reasoners (simp / intro / elim / split)")

end
