signature MINILANG_AUX = sig
include MINILANG_AUX

val variant_name : string -> Name.context -> string * Name.context
val variant_name_list : string list -> string list -> string list
val variant_factname : Proof.context -> string -> string

val induction_tac:
    (string * string list) list Unsynchronized.ref -> int ->
    bool ->
    (binding option * (term * bool)) option list list ->
    (string * typ) list list -> term option list -> thm list option ->
    thm list -> int -> context_tactic

val xOF : bool -> Proof.context -> thm option list -> thm -> thm
val xOF_params : bool ->
  {prove_premise: Proof.context -> thm -> term -> thm option,
   too_many: Proof.context -> {rule: thm, premises: int, facts: int} -> string,
   unfilled: Proof.context ->
     {rule: thm, read: thm, facts: (thm * Position.T) option list, i: int, fact: thm,
      pos: Position.T, current: thm, at: int} -> string}
val xof : Proof.context -> string option list * string option list ->
    (binding * string option * mixfix) list -> thm -> thm

datatype var_name = VN_IndexName of indexname | VN_Name of string
val is_tvar_name : var_name -> bool
val tvar_indexname : var_name -> indexname
val parse_var : string -> indexname

val xwhere : Proof.context ->
      ((var_name * Position.T) * (string * string)) list ->
        (binding * string option * mixfix) list ->
          thm -> thm

val deconflict_bound_names : term -> term

val inst_hol_alls : Proof.context -> (string * cterm) list -> thm -> thm
val inst_universal_quantifiers : Proof.context -> (var_name * term) list * (indexname * typ) list -> thm -> thm
val inst_universal_quantifiers' : Proof.context -> (var_name * string) list -> thm -> thm

val print_toks : Token.src -> string list
val trim_markup : string -> string
val method_sorry : Method.text

val ind_synt' :
      (bool * ((binding option * (term * bool)) option list list *
        (((string * typ) list list * term option list) *
         thm list option))) context_parser
val ind_synt : Context.generic ->
        (bool * ((binding option * (term * bool)) option list list
          * (((string * typ) list list * term option list) *
            thm list option))) parser
val rule_of_ind : Context.generic -> Token.T list -> thm list option
val case_synt' : (bool * (term option list list * thm option)) context_parser
val case_synt : Context.generic -> (bool * (term option list list * thm option)) parser

(* simp_fact_name' is inherited via `include MINILANG_AUX` (aux_thms.ML) *)
val simp_fact_name : Proof.context -> string -> string

val flatten_facts : (string * term list) list -> (string * term) list
val base_name : string -> string
val unflatten_facts : (string * 'a) list -> (string * (string * 'a) list) list
val filter_redundant_facts : (string * term) list -> (string * term) list

val implode_with' : 'a -> 'a list list -> 'a list -> 'a list
val implode_with : 'a -> 'a list list -> 'a list

val strip_meta_and_hol_hhf : term -> (string * typ) list * term list * term

end

structure Minilang_Aux : MINILANG_AUX = struct
open Minilang_Aux

(* the visible text of a string carrying markup (Pure's, which skips hidden
   bodies such as a typing element's type), without DEL characters *)
val trim_markup =
  Protocol_Message.clean_output #> String.translate (fn #"\127" => "" | c => String.str c)


(** Aux Isar Commands **)

local
  (* Split name into base and numeric suffix *)
  fun split_numeric_suffix name =
    let
      val len = String.size name

      (* Find the start position of trailing digits by scanning backwards *)
      val i = Unsynchronized.ref (len - 1)
      val () = while !i >= 0 andalso Char.isDigit (String.sub (name, !i)) do
        i := !i - 1
      val digit_start = !i + 1
    in
      if digit_start = len  (* no trailing digits *)
      then (name, NONE)
      else
        let
          val base = String.substring (name, 0, digit_start)
          val num_str = String.substring (name, digit_start, len - digit_start)
        in
          case Int.fromString num_str of
            SOME num => (base, SOME num)
          | NONE => (name, NONE)  (* shouldn't happen *)
        end
    end

  (* Core scaffold: accepts a predicate to check if a name is used *)
  fun variant_with_predicate is_used name =
    if name = "" then ""
    else
      let
        fun bump x =
          if is_used x
          then
            let
              val (base, num_opt) = split_numeric_suffix x
              val next_num = case num_opt of NONE => 1 | SOME n => n + 1
              val next_name = base ^ Int.toString next_num
            in
              bump next_name
            end
          else x
      in
        bump name
      end
in
  (* Public interface 1: variant using Name.context *)
  fun variant_name name name_ctxt =
    let
      val result = variant_with_predicate (Name.is_declared name_ctxt) name
      val name_ctxt' = if result = "" then name_ctxt
                       else Name.declare result name_ctxt
    in
      (result, name_ctxt')
    end

  (* Public interface 2: batch variant using Name.context *)
  fun variant_name_list used names =
    #1 (Name.make_context used |> fold_map variant_name names)

  (* Public interface 3: variant for fact names using Proof.context *)
  fun variant_factname ctxt name =
    variant_with_predicate (Facts.defined (Proof_Context.facts_of ctxt)) name
end


val ind_hypsN = "IH";

fun preds_of t =
  (case strip_comb t of
    (p as Var _, _) => [p]
  | (p as Free _, _) => [p]
  | (_, ts) => maps preds_of ts);

(*skip: the premises before the case premises in the rule the hook gets (not yet consumed); the
  rule's leading empty-named cases are premises left in front of the case premises, unnamed*)
fun induction_tac IH_map skip =
  Induct.gen_induct_context_tactic (fn arg as ((cases, consumes), th) =>
    if not (forall (null o #2 o #1) cases) then arg
    else
      let
        val (prems, concl) = Logic.strip_horn (Thm.prop_of th);
        val prems' = drop skip prems;
        val ps = preds_of concl;
  
        fun hname_of t =
          if exists_subterm (member (op aconv) ps) t
          then ind_hypsN else Rule_Cases.case_hypsN;
  
        val (unnamed, named) = chop_prefix (fn ((cn, _), _) => cn = "") cases;
        val hnamess = map (map hname_of o Logic.strip_assums_hyp) prems';
        val n = Int.min (length hnamess, length named);
        val cases' =
          unnamed @ map (fn (((cn, _), concls), hns) => ((cn, hns), concls))
            (take n named ~~ take n hnamess);
      in IH_map := map (#1 o #1) (take n named) ~~ take n hnamess
       ; ((cases', consumes), th)
     end);

(** Aux Attributes **)

fun beta_eta_contract_cterm x =
  if (fn t => Term.could_beta_contract t orelse Term.could_eta_contract t) (Thm.term_of x)
  then Thm.dest_arg (Thm.cprop_of (Drule.beta_eta_conversion x))
  else x

local

(* Last-resort discharge (when prove_discharge): prove [premise] outright —
   insert [fact] as an assumption and run a 3s fast_mepo search.
   NONE if the search fails. *)
fun prove_premise ctxt fact premise =
  let val goal = Goal.init (Thm.cterm_of ctxt premise)
      val tac = Method.insert_tac ctxt [fact] 1
                THEN Phi_Sledgehammer_Solver.fast_mepo_tac
                       (Time.fromSeconds 3) ctxt 1
   in case Seq.pull (tac goal)
        of SOME (st', _) => (SOME (Goal.finish ctxt st') handle ERROR _ => NONE)
         | NONE => NONE
  end

(* Object-level fact (\<forall>/\<longrightarrow>) against meta-level rule premise (\<And>/\<Longrightarrow>) — the
   single most frequent discharge failure in agent runs; reported with a
   dedicated hint. *)
fun is_meta_object_clash (Unify_Diagnostic.Clash (a, b)) =
      let val meta = [\<^const_name>\<open>Pure.all\<close>, \<^const_name>\<open>Pure.imp\<close>]
          val obj  = [\<^const_name>\<open>HOL.Trueprop\<close>]
       in (member (op =) meta a andalso member (op =) obj b) orelse
          (member (op =) obj a andalso member (op =) meta b)
      end
  | is_meta_object_clash _ = false

fun list_prems ctxt (Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (_, _, body)) =
      list_prems ctxt body
  | list_prems ctxt (Const (\<^const_name>\<open>Pure.imp\<close>, _) $ prem $ body) =
      Syntax.string_of_term ctxt prem :: list_prems ctxt body
  | list_prems ctxt (Const (\<^const_name>\<open>HOL.Trueprop\<close>, _) $ hol) =
      list_prems_hol ctxt hol
  | list_prems _ _ = []
and list_prems_hol ctxt (Const (\<^const_name>\<open>HOL.All\<close>, _) $ Abs (_, _, body)) =
      list_prems_hol ctxt body
  | list_prems_hol ctxt (Const (\<^const_name>\<open>HOL.implies\<close>, _) $ prem $ body) =
      Syntax.string_of_term ctxt (HOLogic.mk_Trueprop prem) :: list_prems_hol ctxt body
  | list_prems_hol _ _ = []

fun thm_desc fallback th =
  if Thm.has_name_hint th
  then simp_fact_name' (Thm_Name.print (Thm.get_name_hint th))
  else fallback

fun too_many_message ctxt st max_prems len =
  "OF: the fact has " ^ string_of_int max_prems ^
  " premise(s), but " ^ string_of_int len ^
  " discharge argument(s) were given\n" ^
  "the fact is:\n  " ^
  Thm.string_of_thm ctxt st

(*argument i, fact, does not discharge prem of the rule st; diag: their mismatch*)
fun discharge_message ctxt st (i, fact, prem, diag) =
  let
    val st_desc = thm_desc "the fact" st
    val prems_section =
      case list_prems ctxt (Thm.prop_of st) of
        [] => ""
      | prem_strs =>
          "the premises of " ^ st_desc ^ " are:\n" ^
          String.concat (map_index (fn (i, s) =>
            "  " ^ string_of_int (i + 1) ^ ". " ^ s ^ "\n") prem_strs)
    val reason =
      case diag of
        SOME d =>
          Unify_Diagnostic.format_diag_body ctxt d ^
          (if is_meta_object_clash d
           then "\nnote: the premise is a meta-level rule (\<And>/\<Longrightarrow>) but the \
                \discharge argument is an object-level statement (\<forall>/\<longrightarrow>); \
                \the two forms do not unify"
           else "")
      | NONE =>
          "the argument unifies with this premise in isolation; the \
          \failure comes from instantiations conflicting across the \
          \other discharge arguments (or a non-unique unifier)"
  in
    trim_line
      ("cannot discharge premise " ^ string_of_int i ^
       " of " ^ st_desc ^ " with discharge argument " ^
       string_of_int i ^ " (" ^ thm_desc "<unnamed>" fact ^ ")\n" ^
       "the premise is:\n  " ^ Syntax.string_of_term ctxt prem ^ "\n" ^
       "the discharge argument is:\n  " ^ Thm.string_of_thm ctxt fact ^ "\n" ^
       reason ^ "\n" ^ prems_section)
  end

(*The case tags of rule (Rule_Cases) on filled, which is rule, without tags, with premise j
  filled and m premises more in its place, for each (j, m) of fills, from right to left as OF
  fills them: Rule_Attributes.keep_cases of session Concept, without concept premises.  A
  consumed premise filled lowers the count by one and the premises in its place are consumed;
  a premise after the consumed ones filled loses its case, and the premises in its place take
  the name "", which makes no case*)
fun keep_cases ctxt rule fills filled =
  let val tags = Thm.get_tags rule
      val counted = AList.defined (op =) tags "consumes"
      val named = AList.defined (op =) tags "case_names"
      val kept = Rule_Cases.save rule filled
   in if not counted andalso not named then kept
      else
        let
          (*where premise p of rule is in filled*)
          fun moved p = p + fold (fn (j, m) => fn s => if j < p then s + m else s) fills 0
          val (cases, k) = Rule_Cases.get rule
          val k' = moved (k + 1) - 1
          val old = k + 1 upto Thm.nprems_of rule
          val at =
            map_filter (fn (p, c) =>
                if AList.defined (op =) fills p then NONE else SOME (moved p, c))
              (take (length cases) old ~~ take (length old) cases) @
            maps (fn (j, m) =>
                if j > k then map (rpair (("", []), [])) (moved j upto moved j + m) else [])
              fills
          val cases' =
            (k' + 1 upto Thm.nprems_of filled)
            |> map (AList.lookup (op =) at) |> take_prefix is_some |> map the
            |> drop_suffix (fn ((a, _), _) => a = "")
          val name_cases =
            Rule_Cases.cases_hyp_names (map (#1 o #1) cases') (map (#2 o #1) cases')
        in kept
           |> counted ? Rule_Cases.put_consumes (SOME k')
           |> named ? (fn th => #1 (Thm.apply_attribute name_cases th (Context.Proof ctxt)))
        end
  end

in

(*Minilang's part of the parameters of concept's xOF: the same last resort and texts as xOF
  below, the failure diagnosed where it happened*)
fun xOF_params prove_discharge =
  {prove_premise = fn ctxt => fn fact => fn premise =>
     if prove_discharge then prove_premise ctxt fact premise else NONE,
   too_many = fn ctxt => fn {rule, premises, facts} =>
     too_many_message ctxt rule premises facts,
   unfilled = fn ctxt => fn {rule, i, fact, current, at, ...} =>
     let val prem = Thm.prem_of current at
     in discharge_message ctxt rule
          (i, fact, prem, Unify_Diagnostic.diagnose_pair ctxt (Thm.prop_of fact) prem)
     end}

fun xOF prove_discharge ctxt opt_thms st =
  let open Conv
      (* The rule `st` and the discharge facts may be cited from library theories
         unrelated to one another / to Minilang (whose `@{thm ...}` antiquotations
         appear in the resolution below). Move them all into the working theory —
         which has every in-scope fact's home as an ancestor — so the `RSN`/`OF`
         certificate joins below cannot raise "Cannot join unrelated theory
         certificates". *)
      val thy = Proof_Context.theory_of ctxt
      val st = Thm.transfer thy st
      val thms = map (fn NONE => Drule.asm_rl | SOME th => Thm.transfer thy th) opt_thms
      val LEN = length thms

      (* Upper bound on premises that rulify could expose (Pure.imp + HOL.implies,
         traversing through Pure.all / HOL.All). *)
      fun count_prems (Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (_, _, body)) =
            count_prems body
        | count_prems (Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ body) =
            1 + count_prems body
        | count_prems (Const (\<^const_name>\<open>HOL.Trueprop\<close>, _) $ hol) =
            count_prems_hol hol
        | count_prems _ = 0
      and count_prems_hol (Const (\<^const_name>\<open>HOL.All\<close>, _) $ Abs (_, _, body)) =
            count_prems_hol body
        | count_prems_hol (Const (\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ body) =
            1 + count_prems_hol body
        | count_prems_hol _ = 0

      val max_prems = count_prems (Thm.prop_of st)
      val _ = if LEN > max_prems
              then error (too_many_message ctxt st max_prems LEN)
              else ()

      fun rulify N ctxt ctm =
        if N <= Logic.count_prems (Thm.term_of ctm)
        then all_conv ctm
        else case Thm.term_of ctm
          of Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs _ =>
              (arg_conv (abs_conv (rulify N o snd) ctxt)) ctm
           | Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ _ =>
              (arg_conv (rulify (N-1) ctxt)) ctm
           | Const (\<^const_name>\<open>HOL.Trueprop\<close>, _) $ (Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs _) =>
              (rewr_conv Thms.atomize_all'sym then_conv rulify N ctxt) ctm
           | Const (\<^const_name>\<open>HOL.Trueprop\<close>, _) $ (Const(\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ _) =>
              (rewr_conv Thms.atomize_imp'sym then_conv rulify N ctxt) ctm
           | _ => raise THM ("more facts are given than the number of premises of the rule",
                              LEN + 1, st :: thms)
      val st' =
        if LEN <= Thm.nprems_of st then st
        else fconv_rule (rulify LEN ctxt) st
             |> Thm.forall_elim_vars (Thm.maxidx_of st + 1)
      val atomize_back =
        if LEN <= Thm.nprems_of st then I
        else fconv_rule (My_Object_Logic.atomize_conv {strict=true} ctxt)

      (* Report the LEFTMOST diagnosable mismatch (agents read arguments left
         to right), not the position where the right-to-left loop happened to
         stop.  A position is blamed only if both the plain and the rulified
         form of its argument fail the pairwise diagnosis. *)
      fun discharge_fail i0 fact0 rule =
        let
          fun pair_diag f prem =
            Unify_Diagnostic.diagnose_pair ctxt (Thm.prop_of f) prem
          fun blame (j, NONE) = NONE
            | blame (j, SOME f) =
                let val prem = nth (Thm.prems_of st') (j - 1)
                in case (pair_diag f prem,
                         pair_diag (My_Object_Logic.rulify ctxt f) prem)
                     of (SOME d, SOME _) => SOME (j, f, prem, SOME d)
                      | _ => NONE
                end
          val blamed =
            case get_first blame (map_index (fn (k, f) => (k + 1, f)) opt_thms) of
              SOME x => x
            | NONE =>
                let val prem0 = nth (Thm.prems_of rule) (i0 - 1)
                in (i0, fact0, prem0, pair_diag fact0 prem0) end
        in error (discharge_message ctxt st blamed) end

      (* Index-anchored discharge, right to left (mirrors Drule's multi_res):
         each argument meets the ORIGINAL i-th premise even when a more-left
         argument inserts its own premises, and skipped (NONE) positions stay
         skipped.  Per argument: unify; retry with the rulified form
         (\<forall>/\<longrightarrow> \<Rightarrow> \<And>/\<Longrightarrow>); when prove_discharge, prove the premise outright.
         The case tags are kept at each step. *)
      fun seq_discharge rule =
        let
          fun step (_, NONE) rule = rule
            | step (i, SOME fact) rule =
                let val rule' =
                      fact RSN (i, rule)
                      handle THM _ =>
                        (My_Object_Logic.rulify ctxt fact RSN (i, rule)
                         handle THM _ =>
                           (case (if prove_discharge
                                  then prove_premise ctxt fact
                                         (nth (Thm.prems_of rule) (i - 1))
                                  else NONE)
                              of SOME proved =>
                                   (proved RSN (i, rule)
                                    handle THM _ => discharge_fail i fact rule)
                               | NONE => discharge_fail i fact rule))
                 in keep_cases ctxt rule [(i, Thm.nprems_of rule' - Thm.nprems_of rule)] rule'
                end
        in fold step (rev (map_index (fn (k, f) => (k + 1, f)) opt_thms)) rule
        end
      (*the positions filled at once, each with the premises that its fact adds there*)
      val fills = map_filter (fn (k, f) => Option.map (fn th => (k + 1, Thm.nprems_of th - 1)) f)
                    (map_index I opt_thms)
   in ((st' OF thms) |> keep_cases ctxt st' fills handle THM _ => seq_discharge st')
      |> atomize_back
  end

end

fun xof ctxt (args, concl_args) fixes thm =
  (* Transfer the cited rule into the working theory before `thm RS Thms.spec`
     (Thms.spec = @{thm spec} carries Minilang's certificate): a rule cited from a
     theory unrelated to Minilang would otherwise fail the certificate join. *)
  let val thm = Thm.transfer (Proof_Context.theory_of ctxt) thm
      val num_var = length args - length (Term.add_vars (Thm.prop_of thm) [])
      fun spec_rule thm =
        case Thm.concl_of thm
          of Const(\<^const_name>\<open>Trueprop\<close>, _) $ (Const(\<^const_name>\<open>HOL.All\<close>, _) $ _) =>
              thm RS Thms.spec
           | _ => error "More instantiations than variables in theorem"
   in thm
   |> num_var > 0 ? funpow num_var spec_rule
   |> Rule_Insts.of_rule ctxt (args, concl_args) fixes
  end

(* Instantiate HOL.All (∀) bound variables in the conclusion of a theorem.
   Takes a list of (name, cterm) pairs. For each HOL.All-bound variable matching
   a name, reorders quantifiers as needed and applies spec to instantiate it.
   Non-targeted ∀-variables are left unchanged. *)
fun inst_hol_alls ctxt insts thm =
  if null insts then thm
  else let
    datatype quant_kind = QAll | QBall

    fun concl_conv C ctxt ctm =
      case Thm.term_of ctm
        of Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs _ =>
            Conv.arg_conv (Conv.abs_conv (concl_conv C o snd) ctxt) ctm
         | Const(\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ _ =>
            Conv.arg_conv (concl_conv C ctxt) ctm
         | _ => C ctxt ctm

    (* Pull a ∀ or Ball from inside ⟶ consequent(s) to the top *)
    fun pull_rewrite ctm =
      case Thm.term_of ctm of
        Const(\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ (Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs _) =>
          Conv.rewr_conv @{lemma "(P \<longrightarrow> (\<forall>x. Q x)) \<equiv> (\<forall>x. P \<longrightarrow> Q x)" for P Q by auto} ctm
      | Const(\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ (Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs _) =>
          Conv.rewr_conv @{thm pull_Ball_eq} ctm
      | _ => Conv.all_conv ctm

    fun pull_forall ctxt ctm =
      case Thm.term_of ctm of
        Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs _ => Conv.all_conv ctm
      | Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs _ => Conv.all_conv ctm
      | Const(\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ _ =>
          (Conv.arg_conv (pull_forall ctxt) then_conv pull_rewrite) ctm
      | _ => Conv.all_conv ctm

    fun swap_comm ctm =
      case Thm.term_of ctm of
        Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs(_, _,
          Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs _) =>
          Conv.rewr_conv @{thm HOL.all_comm[folded atomize_eq]} ctm
      | Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs(_, _,
          Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs _) =>
          Conv.rewr_conv @{thm All_Ball_comm[folded atomize_eq]} ctm
      | Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs(_, _,
          Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs _) =>
          Conv.rewr_conv @{thm Ball_All_comm[folded atomize_eq]} ctm
      | Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs(_, _,
          Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs _) =>
          Conv.rewr_conv @{thm Ball_Ball_comm[folded atomize_eq]} ctm
      | t => raise TERM ("swap_comm: unexpected quantifier structure", [t])

    fun swap_all [] _ ctm = Conv.all_conv ctm
      | swap_all ((_, NONE) :: L) ctxt ctm =
          let fun swap [] ctm = Conv.all_conv ctm
                | swap ((_, NONE) :: L) ctm = swap L ctm
                | swap ((_, SOME _) :: L) ctm =
                   (swap_comm then_conv Conv.arg_conv (swap L)) ctm
           in (pull_forall ctxt
               then_conv Conv.arg_conv (Conv.abs_conv (swap_all L o snd) ctxt)
               then_conv swap L) ctm end
      | swap_all ((_, SOME _) :: L) ctxt ctm =
          (pull_forall ctxt
           then_conv Conv.arg_conv (Conv.abs_conv (swap_all L o snd) ctxt)) ctm

    fun foralls (Const(\<^const_name>\<open>Trueprop\<close>, _) $ X) = foralls X
      | foralls (Const(\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ X) = foralls X
      | foralls (Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs (name, _, X)) =
          (name, QAll) :: foralls X
      | foralls (Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs (name, _, X)) =
          (name, QBall) :: foralls X
      | foralls (Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs (_, _, X)) = foralls X
      | foralls (Const(\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ X) = foralls X
      | foralls _ = []

    val alls = foralls (Thm.concl_of thm)
            |> map (fn (name, qk) =>
                (qk, case AList.lookup (op =) insts name of
                       SOME ct => SOME ct
                     | NONE => NONE))

    (* Instantiate a single outermost HOL ∀ in the conclusion using spec,
       without bumping any schematic variable indices.
       th has conclusion: ... ⟹ Trueprop(All(Abs(name, T, body)))
       Result:            ... ⟹ Trueprop(body[0 := ct])              *)
    fun spec_no_bump ct th =
      let
        fun get_hol_all (Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs(_, _, b)) = get_hol_all b
          | get_hol_all (Const(\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ b) = get_hol_all b
          | get_hol_all (Const(\<^const_name>\<open>Trueprop\<close>, _) $
              (all as Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs _)) = all
          | get_hol_all t = raise TERM ("spec_no_bump: no HOL.All in conclusion", [t])
        val all_term = get_hol_all (Thm.concl_of th)
        val (allT, abs_body) = case all_term of
            Const(_, allT) $ abs_body => (allT, abs_body)
        val T = Term.domain_type (Term.domain_type allT)
        val spec_inst = @{thm spec}
          |> Thm.instantiate_beta
              (TVars.make [((("'a", 0), \<^sort>\<open>type\<close>), Thm.ctyp_of ctxt T)],
               Vars.make [((("P", 0), T --> \<^typ>\<open>bool\<close>), Thm.cterm_of ctxt abs_body),
                          ((("x", 0), T), ct)])
      in case Seq.pull (Thm.bicompose (SOME ctxt)
              {flatten = true, match = false, incremented = false}
              (false, th, Thm.nprems_of th) 1 spec_inst) of
           SOME (result, _) => result
         | NONE => raise THM ("spec_no_bump: bicompose failed", 0, [th, spec_inst])
      end

    (* Instantiate a single outermost Ball in the conclusion using bspec.
       th has conclusion: ... ⟹ Trueprop(Ball(S, Abs(name, T, body)))
       Result:            ... ⟹ Trueprop(ct ∈ S) ⟹ Trueprop(body[0 := ct]) *)
    fun bspec_no_bump ct th =
      let
        fun get_hol_ball (Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs(_, _, b)) = get_hol_ball b
          | get_hol_ball (Const(\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ b) = get_hol_ball b
          | get_hol_ball (Const(\<^const_name>\<open>Trueprop\<close>, _) $
              (ball as Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs _)) = ball
          | get_hol_ball t = raise TERM ("bspec_no_bump: no Set.Ball in conclusion", [t])
        val ball_term = get_hol_ball (Thm.concl_of th)
        val (set_term, abs_body) = case ball_term of
            Const(_, _) $ set_term $ abs_body => (set_term, abs_body)
        val T = case abs_body of Abs(_, T, _) => T
        val bspec_inst = @{thm bspec}
          |> Thm.instantiate_beta
              (TVars.make [((("'a", 0), \<^sort>\<open>type\<close>), Thm.ctyp_of ctxt T)],
               Vars.make [((("A", 0), HOLogic.mk_setT T), Thm.cterm_of ctxt set_term),
                          ((("P", 0), T --> \<^typ>\<open>bool\<close>), Thm.cterm_of ctxt abs_body),
                          ((("x", 0), T), ct)])
      in case Seq.pull (Thm.bicompose (SOME ctxt)
              {flatten = true, match = false, incremented = false}
              (false, th, Thm.nprems_of th) 1 bspec_inst) of
           SOME (result, _) => result
         | NONE => raise THM ("bspec_no_bump: bicompose failed", 0, [th, bspec_inst])
      end

    (* Strip all outermost Pure.all from a theorem, returning the free
       cterms introduced (in order) so they can be re-introduced later.
       Needed because spec_no_bump/bspec_no_bump extract raw terms from
       the conclusion and fail on loose Bound variables from enclosing ⋀. *)
    fun strip_pure_foralls thm =
      case Thm.prop_of thm of
        Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs(name, T, _) =>
          let val frees = Term.add_free_names (Thm.prop_of thm) []
              val name' = singleton (Name.variant_list frees) name
              val free_ct = Thm.cterm_of ctxt (Free(name', T))
              val (cts, thm') = strip_pure_foralls (Thm.forall_elim free_ct thm)
          in (free_ct :: cts, thm') end
      | _ => ([], thm)

  in Conv.fconv_rule (concl_conv (fn ctxt =>
          HOLogic.Trueprop_conv (swap_all alls ctxt)) ctxt) thm
     |> (fn thm =>
       let val (free_cts, thm') = strip_pure_foralls thm
           val thm'' = fold (fn (QAll, SOME ct) => spec_no_bump ct
                              | (QBall, SOME ct) => bspec_no_bump ct
                              | (_, NONE) => I) alls thm'
       in fold Thm.forall_intr free_cts thm'' end)
  end

datatype var_name = VN_IndexName of indexname | VN_Name of string

fun is_tvar_name (VN_Name s) = String.isPrefix "'" s
  | is_tvar_name (VN_IndexName (s, _)) = String.isPrefix "'" s

fun tvar_indexname (VN_Name s) = (s, 0)
  | tvar_indexname (VN_IndexName idx) = idx

(* Parse a schematic-variable display name (e.g. "?x", "?'a", "?c.5") into
   an indexname. Handles both term vars and type vars (leading "'"). *)
fun parse_var v =
  case Lexicon.read_variable v of
    SOME ix => ix
  | NONE => error ("Malformed schematic variable name: `" ^ v ^ "`")

fun display_of_indexname (x, 0) = x
  | display_of_indexname xi = unprefix "?" (Term.string_of_vname xi)

(* Rename bound variables (Abs names) to avoid clashes with free variables
   in the term, schematic variable display names, and names declared in the
   proof context.  Pure display utility — does not change the theorem. *)
fun deconflict_bound_names' term =
  let
    val var_idxnames = Term.add_var_names term []
    val var_display_names = map display_of_indexname var_idxnames
    (* Seed the avoidance context with the term's free variables AND the short
       (base) names of constants occurring in the term, not only schematic
       display names: a bound variable whose name clashes with a free var or a
       constant short-name sitting in a SIBLING subterm (e.g. the range `{0..n}`
       of a summation) is otherwise left un-renamed, because the per-binder
       check below only sees names inside that binder's own body. *)
    val free_names = Term.add_free_names term []
    val const_base_names = map Long_Name.base_name (Term.add_const_names term [])
    val initial_name_ctx =
      Name.make_context []
      |> fold Name.declare var_display_names
      |> fold Name.declare free_names
      |> fold Name.declare const_base_names
    fun declare_all tab ctx = Symtab.fold (fn (n, _) => Name.declare n) tab ctx
    fun deconflict name_ctx (Abs (name, ty, body)) =
          let val (body', body_names) = deconflict (Name.declare name name_ctx) body
              val (name', _) = variant_name name (declare_all body_names name_ctx)
              val changed = name' <> name orelse is_some body'
              val body'' = the_default body body'
           in (if changed then SOME (Abs (name', ty, body'')) else NONE,
               Symtab.insert_set name' body_names)
          end
      | deconflict name_ctx (f $ x) =
          let val (f', f_names) = deconflict name_ctx f
              val (x', x_names) = deconflict name_ctx x
           in (case (f', x')
                of (SOME f, NONE) => SOME (f $ x)
                 | (SOME f, SOME x) => SOME (f $ x)
                 | (NONE, SOME x) => SOME (f $ x)
                 | (NONE, NONE) => NONE,
               Symtab.merge (K true) (f_names, x_names))
          end
      | deconflict _ (Free (n, _)) = (NONE, Symtab.insert_set n Symtab.empty)
      | deconflict _ (Var (xi, _)) = (NONE, Symtab.insert_set (display_of_indexname xi) Symtab.empty)
      | deconflict _ _ = (NONE, Symtab.empty)
   in #1 (deconflict initial_name_ctx term)
  end

fun deconflict_bound_names term =
  case deconflict_bound_names' term
    of SOME ret => ret
     | NONE => term

(* Instantiate universal quantifiers and schematic variables in a theorem by name.
   Handles three kinds of variables:
   - Pure.all (⋀x. ...) — outermost meta-level quantifiers
   - HOL.All (∀x. ...) — object-level quantifiers in the conclusion
   - Schematic variables (?x) — anywhere in the theorem
   Each instantiation is classified automatically based on where the variable name
   appears in the theorem. *)
fun inst_universal_quantifiers ctxt (insts, tinsts) thm =
  let
    (* Transfer the cited rule into the working theory up front: the quantifier
       instantiation below combines it with Minilang-compiled antiquotations
       (`inst_hol_alls`'s `Conv.rewr_conv @{lemma ...}` / `@{thm ...}`, etc.). A
       rule cited from a theory unrelated to Minilang would otherwise raise
       "Cannot join unrelated theory certificates" during those rewrites. *)
    val thm = Thm.transfer (Proof_Context.theory_of ctxt) thm
    (* === Phase 0: Instantiate type variables === *)
    val thm = if null tinsts then thm
              else let
                val tvars_list = Term.add_tvars (Thm.prop_of thm) []
                fun find_sort idx =
                  case find_first (fn (idx', _) => idx = idx') tvars_list of
                    SOME (_, sort) => sort
                  | NONE => error ("Type variable " ^ quote (Term.string_of_vname idx) ^
                                   " is not found in the rule")
                val cinsts = map (fn (idx, T) =>
                  ((idx, find_sort idx), Thm.ctyp_of ctxt T)) tinsts
              in Thm.instantiate (TVars.make cinsts, Vars.empty) thm
                 handle THM (msg, _, _) =>
                   error ("type mismatch in type variable instantiation:\n  " ^
                          String.translate (fn #"\n" => "\n  " | c => str c) msg)
              end

    val prop = Thm.prop_of thm

    (* === Bump schematic indices in value terms to avoid capture ===
       If any value term contains schematic variables, bump their indices
       above the theorem's maxidx so they can't collide with the theorem's
       own schematics during multi-phase instantiation. *)
    val value_vars = fold (Term.add_vars o snd) insts []
    val offset = if null value_vars then 0
                 else Thm.maxidx_of thm + 1
    val insts = if offset = 0 then insts
                else map (fn (vn, t) => (vn, Logic.incr_indexes ([], offset) t)) insts
    val bumped_vars = if offset = 0 then []
                      else map (fn ((n, i), T) => ((n, i + offset), T)) value_vars

    (* === Classification === *)

    val schematic_vars = Term.add_vars prop []

    fun strip_pure_alls (Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs(name, T, body)) =
          (name, T) :: strip_pure_alls body
      | strip_pure_alls (Const(\<^const_name>\<open>Pure.all\<close>, Type(_, [T, _])) $ _) =
          ("_", T) :: []  (* eta-contracted *)
      | strip_pure_alls _ = []
    val pure_all_vars = strip_pure_alls prop

    fun get_body (Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs(_, _, body)) = get_body body
      | get_body (Const(\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ body) = get_body body
      | get_body t = t
    fun strip_hol_alls (Const(\<^const_name>\<open>Trueprop\<close>, _) $ X) = strip_hol_alls X
      | strip_hol_alls (Const(\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ X) = strip_hol_alls X
      | strip_hol_alls (Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs(name, T, X)) =
          (name, T) :: strip_hol_alls X
      | strip_hol_alls (Const(\<^const_name>\<open>Set.Ball\<close>, _) $ _ $ Abs(name, T, X)) =
          (name, T) :: strip_hol_alls X
      | strip_hol_alls _ = []
    val hol_all_vars = strip_hol_alls (get_body prop)

    (* Build name mappings, split into display and raw layers for VN_Name priority. *)
    val deconf_prop = deconflict_bound_names prop
    val display_pure_names = map fst (strip_pure_alls deconf_prop)
    val display_hol_names = map fst (strip_hol_alls (get_body deconf_prop))
    val pure_display_map = ListPair.zip (display_pure_names, map fst pure_all_vars)
    val hol_display_map = ListPair.zip (display_hol_names, map fst hol_all_vars)
    val pure_raw_map = map (fn (n, _) => (n, n)) pure_all_vars
    val hol_raw_map = map (fn (n, _) => (n, n)) hol_all_vars
    (* Merged map for VN_IndexName (display entries first for priority) *)
    val pure_name_map = pure_display_map @ pure_raw_map |> distinct (eq_fst (op =))
    val hol_name_map = hol_display_map @ hol_raw_map |> distinct (eq_fst (op =))

    (* Deconflicted schematic display names: the printer renames schematics to
       avoid context-fixed names and term Frees.  Replicate that here so that
       VN_Name can match what the agent actually sees. *)
    val sch_taken = fold (Name.declare o fst) (Term.add_frees prop [])
                         (Variable.names_of ctxt)
    val (_, schematic_deconf_map) = fold (fn ((n, i), _) => fn (ctx, acc) =>
        let val dn = display_of_indexname (n, i)
            val (dn', ctx') = variant_name dn ctx
        in (ctx', if dn' = dn then acc else (dn', (n, i)) :: acc) end
      ) schematic_vars (sch_taken, [])

    (* Resolve a var_name to (phase, key) where
       phase 1 key = indexname (schematic), phase 2/3 key = string (raw bound name) *)
    datatype resolved = R_Schematic of indexname | R_Pure of string | R_HOL of string

    fun resolve (VN_IndexName idx) =
          if exists (fn (idx', _) => idx = idx') schematic_vars
          then R_Schematic idx
          else let val dn = display_of_indexname idx
               in case AList.lookup (op =) pure_name_map dn of
                    SOME raw => R_Pure raw
                  | NONE => case AList.lookup (op =) hol_name_map dn of
                              SOME raw => R_HOL raw
                            | NONE => error ("Variable " ^ Term.string_of_vname idx ^
                                             " is not found in the rule")
               end
      | resolve (VN_Name name) =
          (* Priority: deconflicted bound display → schematic (deconf then raw) → original bound *)
          case AList.lookup (op =) pure_display_map name of
            SOME raw => R_Pure raw
          | NONE =>
          case AList.lookup (op =) hol_display_map name of
            SOME raw => R_HOL raw
          | NONE =>
          case AList.lookup (op =) schematic_deconf_map name of
            SOME idx => R_Schematic idx
          | NONE =>
          case find_first (fn ((n, i), _) => display_of_indexname (n, i) = name) schematic_vars of
            SOME (idx, _) => R_Schematic idx
          | NONE =>
          case AList.lookup (op =) pure_raw_map name of
            SOME raw => R_Pure raw
          | NONE =>
          case AList.lookup (op =) hol_raw_map name of
            SOME raw => R_HOL raw
          | NONE =>
          (* Base-name fallback: a bare name matches a schematic by base name,
             ignoring index, when unambiguous — rescues facts whose schematic
             landed at a non-zero index (e.g. ?k1, from Variable.export bumping a
             for_any var past a co-occurring schematic) that the agent only ever
             saw / named as `k`. Reached only when every preceding clause
             returned NONE, i.e. the original error path; an index-0 ?k is
             already caught by the display match above, so this only ever sees
             non-zero-index schematics. *)
          (case filter (fn ((n, _), _) => n = name) schematic_vars of
             [(idx, _)] => R_Schematic idx
           | [] => error ("Variable " ^ quote name ^ " is not found in the rule")
           | matches =>
               let val cands = matches
                     |> sort (int_ord o apply2 (snd o #1))   (* ascending by index: ?k1, ?k2 *)
                     |> map (Term.string_of_vname o #1)
               in error ("Variable " ^ quote name ^
                         " is ambiguous in the rule; it matches multiple schematic \
                         \variables: " ^ commas cands ^
                         ". Write the indexed form to disambiguate, e.g. " ^
                         hd cands ^ ".")
               end)

    val (schematic_insts, pure_insts, hol_insts) =
      fold_rev (fn (vn, t) => fn (si, pi, hi) =>
        case resolve vn of
          R_Schematic idx => ((idx, t) :: si, pi, hi)
        | R_Pure raw => (si, (raw, t) :: pi, hi)
        | R_HOL raw => (si, pi, (raw, t) :: hi)
      ) insts ([], [], [])

    (* === Phase 1: Instantiate outermost Pure.all variables === *)
    fun inst_pure insts thm =
      if null insts then thm
      else let
        fun process thm =
          case Thm.prop_of thm of
            Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs(name, T, _) =>
              (case AList.lookup (op =) insts name of
                SOME t =>
                  process (Thm.forall_elim (Thm.cterm_of ctxt t) thm)
              | NONE =>
                  let val frees = Term.add_free_names (Thm.prop_of thm) []
                      val name' = singleton (Name.variant_list frees) name
                      val free_ct = Thm.cterm_of ctxt (Free(name', T))
                      val thm' = process (Thm.forall_elim free_ct thm)
                   in Thm.forall_intr free_ct thm' end)
          | _ => thm
      in process thm end

    val thm1 = inst_pure pure_insts thm
               handle THM (msg, _, _) =>
                 error ("type mismatch in instantiation of meta-universal (\<And>) \
                        \variable:\n  " ^
                        String.translate (fn #"\n" => "\n  " | c => str c) msg)

    (* === Phase 2: Instantiate schematic variables === *)
    fun inst_schematic insts thm =
      if null insts then thm
      else let
        val var_names = Term.add_var_names (Thm.prop_of thm) []
        val _ = map (fn (idx, _) =>
          if member (op =) var_names idx then ()
          else error ("Variable " ^ Term.string_of_vname idx ^ " is not found in the rule"))
          insts
        val ct_insts = map (fn (idx, t) => (idx, Thm.cterm_of ctxt t)) insts
        (* show_sorts so the type-mismatch message infer_instantiate_types
           builds (Pure/drule.ML) annotates type variables with their sorts;
           matches the convention in Unify_Diagnostic.format_diag_body. *)
        val ctxt_sorts = Config.put show_sorts true ctxt
      in Drule.infer_instantiate ctxt_sorts ct_insts thm
         handle THM (msg, _, _) =>
           let val cleaned =
                 perhaps (try (unprefix "infer_instantiate_types: ")) msg
               val indented =
                 String.translate (fn #"\n" => "\n  " | c => str c) cleaned
           in error ("type mismatch in instantiation:\n  " ^ indented) end
      end

    val thm2 = inst_schematic schematic_insts thm1

    (* === Phase 3: Instantiate HOL.All variables in conclusion === *)
    val hol_cterm_insts = map (fn (name, t) => (name, Thm.cterm_of ctxt t)) hol_insts
    val thm3 = inst_hol_alls ctxt hol_cterm_insts thm2
               handle THM (msg, _, _) =>
                 error ("type mismatch in instantiation of HOL-universal (\<forall>) or \
                        \bounded-universal (\<forall>\<in>) variable:\n  " ^
                        String.translate (fn #"\n" => "\n  " | c => str c) msg)

    (* === Unbump: restore original indices of value schematics === *)
    val thm4 = if offset = 0 then thm3
               else let
                 val result_vars = Term.add_vars (Thm.prop_of thm3) []
                 val unbump = map_filter (fn ((n, i), T) =>
                     if exists (fn ((n', i'), T') => n = n' andalso i = i' andalso T = T')
                              result_vars
                     then SOME (((n, i), T), Thm.cterm_of ctxt (Var ((n, i - offset), T)))
                     else NONE) bumped_vars
               in if null unbump then thm3
                  else Thm.instantiate (TVars.empty, Vars.make unbump) thm3
               end

  in thm4 end

fun inst_universal_quantifiers' ctxt insts thm =
  let
    val (tinst_raw, inst_raw) = List.partition (is_tvar_name o fst) insts
    val tinsts = map (fn (vn, src) =>
      (tvar_indexname vn, Syntax.read_typ ctxt src)) tinst_raw
    val (vns, raws) = ListPair.unzip inst_raw
    val terms = Syntax.read_terms
      (Proof_Context.set_mode Proof_Context.mode_pattern ctxt) raws
  in inst_universal_quantifiers ctxt (vns ~~ terms, tinsts) thm
  end

fun xwhere ctxt inst0 fixes thm =
  let
    val raw_insts = map (fn ((vn, _), (_, src)) => (vn, src)) inst0

    val (tinst_raw, inst_raw) = List.partition (is_tvar_name o fst) raw_insts
    val tinsts = map (fn (vn, src) =>
      (tvar_indexname vn, Syntax.read_typ ctxt src)) tinst_raw

    val (vns, ss) = ListPair.unzip inst_raw

    (* Build eigen-context: declare theorem's tvars/vars for type inference,
       then add user fixes from the `for` clause. *)
    val tvars = TVars.build (Thm.fold_terms {hyps = false} TVars.add_tvars thm)
    val vars = Vars.build (Thm.fold_terms {hyps = false} Vars.add_vars thm)
    val (_, ctxt1) = ctxt
      |> TVars.fold (Variable.declare_internal o Logic.mk_type o TVar o #1) tvars
      |> Vars.fold (Variable.declare_internal o Var o #1) vars
      |> Proof_Context.add_fixes_cmd fixes

    val ts = Syntax.read_terms
      (Proof_Context.set_mode Proof_Context.mode_pattern ctxt1) ss
      |> Variable.export_terms ctxt1 ctxt

    val insts = vns ~~ ts
  in (inst_universal_quantifiers ctxt (insts, tinsts) thm
        handle ERROR msg =>
          error (msg ^ "\nthe rule is:\n  " ^ Thm.string_of_thm ctxt thm))
     |> Rule_Cases.save thm
  end


fun print_toks [] = []
  | print_toks toks =
  let open Token Position
      fun assmble _ [] = []
        | assmble NONE (tok :: toks) =
            let val pos  = pos_of tok
             in case (line_of pos, end_offset_of pos)
             of (SOME line, SOME ofst') =>
                     " " :: unparse tok :: assmble (SOME (line, ofst')) toks
              | _ => " " :: unparse tok :: assmble NONE toks
            end
        | assmble (SOME (line0, ofst0)) (tok :: toks) =
            let val pos  = pos_of tok
             in case (line_of pos, offset_of pos, end_offset_of pos)
             of (SOME line, SOME ofst, SOME ofst') =>
                  if line = line0 andalso ofst0 = ofst
                  then unparse tok :: assmble (SOME (line, ofst')) toks
                  else " " :: unparse tok :: assmble (SOME (line, ofst')) toks
              | _ => " " :: unparse tok :: assmble NONE toks
            end
   in tl (assmble NONE toks)
  end


val method_sorry = Method.Basic (fn _ =>
      CONTEXT_METHOD (fn _ => fn (ctxt, st) =>
      TACTIC_CONTEXT ctxt (ALLGOALS (Skip_Proof.cheat_tac ctxt) st)))


local (*copied from $ISABELLE_HOME/src/Tools/induct.ML*)

val arbitraryN = "arbitrary";
val takingN = "taking";
val ruleN = "rule";

fun unless_more_args scan = Scan.unless (Scan.lift
  ((Args.$$$ arbitraryN || Args.$$$ takingN || Args.$$$ Induct.typeN ||
    Args.$$$ Induct.predN || Args.$$$ Induct.setN || Args.$$$ ruleN) -- Args.colon)) scan;

val inst = Scan.lift (Args.$$$ "_") >> K NONE || Args.term >> SOME;

val inst' = Scan.lift (Args.$$$ "_") >> K NONE ||
  Args.term >> (SOME o rpair false) ||
  Scan.lift (Args.$$$ "(") |-- (Args.term >> (SOME o rpair true)) --|
    Scan.lift (Args.$$$ ")");

val def_inst =
  ((Scan.lift (Args.binding --| (Args.$$$ "\<equiv>" || Args.$$$ "==")) >> SOME)
      -- (Args.term >> rpair false)) >> SOME ||
    inst' >> Option.map (pair NONE);

val free = Args.context -- Args.term >> (fn (_, Free v) => v | (ctxt, t) =>
  error ("Bad free variable: " ^ Syntax.string_of_term ctxt t));

val arbitrary = Scan.optional (Scan.lift (Args.$$$ arbitraryN -- Args.colon) |--
  Parse.and_list1' (Scan.repeat (unless_more_args free))) [];

val taking = Scan.optional (Scan.lift (Args.$$$ takingN -- Args.colon) |--
  Scan.repeat1 (unless_more_args inst)) [];

fun single_rule [rule] = rule
  | single_rule _ = error "Single rule expected";

fun named_rule k arg get =
  Scan.lift (Args.$$$ k -- Args.colon) |-- Scan.repeat arg :|--
    (fn names => Scan.peek (fn context => Scan.succeed (names |> map (fn name =>
      (case get (Context.proof_of context) name of SOME x => x
      | NONE => error ("No rule for " ^ k ^ " " ^ quote name))))));

fun rule get_type get_pred =
  named_rule Induct.typeN (Args.type_name {proper = false, strict = false}) get_type ||
  named_rule Induct.predN (Args.const {proper = false, strict = false}) get_pred ||
  named_rule Induct.setN (Args.const {proper = false, strict = false}) get_pred ||
  Scan.lift (Args.$$$ ruleN -- Args.colon) |-- Attrib.thms;

val induct_rule = rule Induct.lookup_inductT Induct.lookup_inductP;
val cases_rule = rule Induct.lookup_casesT Induct.lookup_casesP >> single_rule;



in

val ind_synt' =
      (Scan.lift (Args.mode Induct.no_simpN) --
      (Parse.and_list' (Scan.repeat (unless_more_args def_inst)) --
        (arbitrary -- taking -- Scan.option induct_rule)))

fun ind_synt ctxt toks = case ind_synt' (ctxt, toks) of (x, (_, toks)) => (x,toks)
fun rule_of_ind ctxt toks =
  case ind_synt ctxt toks
    of ((_, (_, ((_, _), opt_rule))), _) => opt_rule

val case_synt' =
      (Scan.lift (Args.mode Induct.no_simpN) --
        (Parse.and_list' (Scan.repeat (unless_more_args inst)) -- Scan.option cases_rule))

fun case_synt ctxt toks = case case_synt' (ctxt, toks) of (x, (_, toks)) => (x,toks)

(* moved to aux_thms.ML (load-order: unify_diagnostic.ML needs it before
   this file loads); re-exported here for existing callers *)
val simp_fact_name' = Minilang_Aux.simp_fact_name'

fun simp_fact_name ctxt name =
  if String.isPrefix "local." name
  then let
      val name' = String.substring (name, 6, size name - 6)
      val ths  = Proof_Context.get_thms ctxt name
      val ths' = Proof_Context.get_thms ctxt name'
   in if eq_list (Thm.equiv_thm (Proof_Context.theory_of ctxt)) (ths, ths')
     then name'
     else name
  end
  else name

(* Flatten facts: convert (string * term list) list to (string * term) list with indexing *)
(* Also applies simp_fact_name' to strip "local." prefix from all names *)
fun flatten_facts (facts: (string * term list) list) : (string * term) list =
  maps (fn (name, terms) =>
    let val simp_name = simp_fact_name' name
    in case terms of
      [single_term] => [(simp_name, single_term)]
    | _ => map_index (fn (i, term) =>
            (String.concat [simp_name, "(", string_of_int (i + 1), ")"], term)) terms
    end
  ) facts

(* Extract base name from indexed name like "that(1)" -> "that" *)
fun base_name name =
  case String.tokens (fn c => c = #"(") name of
    [base, _] => base
  | _ => name

(* Inverse of flatten_facts: group consecutive entries sharing the same base
   name (via base_name) into one (base_name, atoms) entry. Each atom retains
   its original flat external name so downstream consumers don't need to
   re-derive it. Input entries are assumed to appear in per-group contiguous
   runs, as flatten_facts emits them. Names without a "(k)" suffix form
   singleton groups. *)
fun unflatten_facts (facts: (string * 'a) list) : (string * (string * 'a) list) list =
  let
    fun emit acc (base, pairs) = (base, rev pairs) :: acc
    fun loop [] cur acc =
          (case cur of NONE => rev acc | SOME g => rev (emit acc g))
      | loop ((name, v) :: rest) cur acc =
          let val b = base_name name in
            case cur of
              NONE => loop rest (SOME (b, [(name, v)])) acc
            | SOME (cb, pairs) =>
                if b = cb
                then loop rest (SOME (cb, (name, v) :: pairs)) acc
                else loop rest (SOME (b, [(name, v)])) (emit acc (cb, pairs))
          end
  in loop facts NONE [] end

(* Filter out redundant "that" and "assms" entries that just alias other facts *)
(* Works on flattened (string * term) list with indexed names *)
fun filter_redundant_facts (local_facts: (string * term) list) : (string * term) list =
  let
    (* Collect all terms NOT from "that" *)
    val other_than_that =
      local_facts
        |> filter (fn (name, _) => base_name name <> "that")
        |> map #2
        |> distinct (op aconv)

    (* Collect all terms NOT from "that" or "assms" *)
    val other_than_that_assms =
      local_facts
        |> filter (fn (name, _) =>
            let val base = base_name name
            in base <> "that" andalso base <> "assms" end)
        |> map #2
        |> distinct (op aconv)
  in
    local_facts
      |> filter (fn (name, term) =>
          let val base = base_name name
          in
            if base = "that"
            then not (member (op aconv) other_than_that term)
            else if base = "assms"
            then not (member (op aconv) other_than_that_assms term)
            else true
          end)
  end

end




fun implode_with' _ []  R = R
  | implode_with' _ [x] R = x @ R
  | implode_with' s (h::L) R = h @ s :: implode_with' s L R

fun implode_with _ [] = []
  | implode_with _ [x] = x
  | implode_with s (h::L) = h @ s :: implode_with s L

fun strip_meta_and_hol_hhf term =
  let fun strip (V,P) (Const(\<^const_name>\<open>Pure.imp\<close>, _) $ H $ B) = strip (V,H::P) B
        | strip (V,P) (Const(\<^const_name>\<open>HOL.implies\<close>, _) $ H $ B) = strip (V,H::P) B
        | strip (V,P) (Const(\<^const_name>\<open>Pure.all\<close>, _) $ Abs (a, T, B)) = strip ((a,T)::V,P) B
        | strip (V,P) (Const(\<^const_name>\<open>HOL.All\<close>, _) $ Abs (a, T, B)) = strip ((a,T)::V,P) B
        | strip (V,P) (\<^Const>\<open>Pure.all ty\<close> $ X) =
            strip (V,P) (\<^Const>\<open>Pure.all ty\<close> $ Abs ("_", ty, Term.incr_boundvars 1 X $ Bound 0))
        | strip (V,P) (\<^Const>\<open>HOL.All ty\<close> $ X) =
            strip (V,P) (\<^Const>\<open>HOL.All ty\<close> $ Abs ("_", ty, Term.incr_boundvars 1 X $ Bound 0))
        | strip (V,P) (\<^Const>\<open>Trueprop\<close> $ X) = strip (V,P) X
        | strip (V,P) (Const(\<^const_name>\<open>Set.Ball\<close>, _) $ S $ Abs (a, T, B)) =
            strip ((a,T)::V, HOLogic.mk_mem (Bound 0, Term.incr_boundvars 1 S) :: P) B
        | strip (V,P) X = (rev V, rev P, X)
   in strip ([],[]) term end


end
(*TEMPORARY hunt marker (`exception Option`, 2026-09-03): forces this session to
  rebuild so its ROOT ML_debugger option takes effect (a ROOT options change alone
  does not enter the session digest).  Delete with the hunt.*)
