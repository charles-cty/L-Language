(** Resolve source proof references separately from the rules recorded in evidence. User theorems
    take precedence over built-in references. *)
type builtin = Automatic | Hypothesis

let builtin = function
  | "auto" | "arithmetic" | "reflexivity" -> Some Automatic
  | "induction" -> Some Hypothesis
  | _ -> None

type 'term t =
  | Theorem of string
  | Instance of { arguments : 'term list; conclusion : 'term; premises : ('term * 'term t) list }
  | Generalization of { variable : 'term; term : 'term; strengthened : 'term; proof : 'term t }
  | Scheme of {
      definition : string option;
      predicate : 'term;
      measure : 'term;
      generalized : 'term list;
      proof : 'term t;
    }
  | Function_contract of string
  | Rewrite of {
      theorem : string;
      dependencies : string list;
      before : 'term;
      after : 'term;
      branch : 'term list;
      premises : ('term * 'term t) list;
    }
  | Local_fact of { source : 'term; conclusion : 'term; premises : ('term * 'term t) list }
  | Split of { goal : 'term; condition : 'term; yes : 'term t; no : 'term t }
  | Subgoals of 'term t * 'term t list
  | Congruence of 'term t list
  | Contextual of 'term * 'term
  | Chain of 'term t list
  | Assumption
  | Grade_order
  | Linear_arithmetic of string
  | Interval
  | Forest_bound
  | Empty_forall
  | Bounded_forall
  | Bounded_exists
  | Exhaustive_match
  | Callback_domain
  | Conjunction
  | Vacuous_implication
  | Equivalence
  | Disjunction
  | Shape_equality
  | Coordinate_congruence
  | Update_frame
  | Empty_prefix_frame
  | Borrowed_frame
  | Scatter_frame
  | Value_extensionality
  | Array_extensionality
  | Induction_hypothesis
  | Implication_introduction
  | Scoped_completion
  | Goal_identity
  | Chain_endpoints
  | Case_elimination
  | Natural_induction
  | Array_induction
  | Inconsistent_premises
  | Structured_completion
  | Termination

let rec name = function
  | Instance _ -> "generalized induction hypothesis"
  | Generalization _ -> "generalization"
  | Scheme { definition = Some name; _ } -> "induction from " ^ name
  | Scheme _ -> "automatic natural induction"
  | Rewrite step -> "rewrite: " ^ step.theorem
  | Local_fact _ -> "local implication"
  | Split _ -> "automatic case split"
  | Subgoals (rule, _) -> name rule
  | Contextual _ -> "contextual simplification"
  | Chain _ -> "conditional rewriting"
  | Congruence _ -> "function congruence"
  | Theorem name -> "theorem application: " ^ name
  | Function_contract name -> "checked function contract: " ^ name
  | Assumption -> "local equality/assumption"
  | Grade_order -> "grade ordering"
  | Interval -> "linear simplification and integer bounds"
  | Linear_arithmetic _ -> "trusted cvc5/QF_LIA"
  | Forest_bound -> "parent vector powers and finite forest bound"
  | Empty_forall -> "empty bounded forall"
  | Bounded_forall -> "bounded forall"
  | Bounded_exists -> "bounded exists"
  | Exhaustive_match -> "exhaustive match cases"
  | Callback_domain -> "guarded callback domain"
  | Conjunction -> "conjunction"
  | Vacuous_implication -> "vacuous implication"
  | Equivalence -> "logical equivalence"
  | Disjunction -> "disjunction"
  | Shape_equality -> "array shape equality"
  | Coordinate_congruence -> "array coordinate congruence"
  | Update_frame -> "single-element update frame"
  | Empty_prefix_frame -> "empty prefix frame"
  | Borrowed_frame -> "borrowed interval frame"
  | Scatter_frame -> "scatter coordinate frame"
  | Value_extensionality -> "structural value extensionality"
  | Array_extensionality -> "array extensionality"
  | Induction_hypothesis -> "induction hypothesis"
  | Implication_introduction -> "implication introduction"
  | Scoped_completion -> "scoped proof completion"
  | Goal_identity -> "goal identity"
  | Chain_endpoints -> "homogeneous chain endpoints"
  | Case_elimination -> "case elimination"
  | Natural_induction -> "natural induction"
  | Array_induction -> "array induction"
  | Inconsistent_premises -> "inconsistent premises"
  | Structured_completion -> "structured proof completion"
  | Termination -> "finite primitives, loop measures, established callback termination"

let rec dependencies = function
  | Instance step ->
      "proof rules" :: List.concat_map (fun (_, proof) -> dependencies proof) step.premises
  | Generalization step -> "proof rules" :: dependencies step.proof
  | Scheme scheme ->
      List.map (fun name -> "contract:" ^ name) (Option.to_list scheme.definition)
      @ ("natural induction" :: dependencies scheme.proof)
  | Function_contract name -> [ "contract:" ^ name ]
  | Rewrite step ->
      (("theorem:" ^ step.theorem) :: step.dependencies)
      @ List.concat_map (fun (_, proof) -> dependencies proof) step.premises
  | Local_fact step ->
      "proof rules" :: List.concat_map (fun (_, proof) -> dependencies proof) step.premises
  | Split { yes; no; _ } -> "proof rules" :: (dependencies yes @ dependencies no)
  | Subgoals (rule, children) -> dependencies rule @ List.concat_map dependencies children
  | Contextual _ -> [ "proof rules" ]
  | Chain steps | Congruence steps -> "proof rules" :: List.concat_map dependencies steps
  | Interval -> [ "VC encoder"; "integer bounds" ]
  | Linear_arithmetic _ -> [ "VC encoder"; "cvc5" ]
  | Update_frame | Scatter_frame | Borrowed_frame | Empty_prefix_frame | Disjunction | Equivalence
  | Array_extensionality | Bounded_forall | Bounded_exists | Natural_induction | Array_induction
  | Induction_hypothesis | Exhaustive_match | Inconsistent_premises | Forest_bound
  | Coordinate_congruence | Vacuous_implication | Callback_domain | Value_extensionality | Theorem _
  | Assumption | Grade_order | Empty_forall | Conjunction | Shape_equality
  | Implication_introduction | Scoped_completion | Goal_identity | Chain_endpoints
  | Case_elimination | Structured_completion | Termination ->
      [ "proof rules"; "primitive contracts" ]
