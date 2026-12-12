(** Resolve source proof references separately from the rules recorded in evidence. User theorems
    take precedence over built-in references. *)
type builtin = Automatic | Hypothesis

let builtin = function
  | "maskSum" | "pointwiseMax" | "arithmetic" | "reflexivity" | "gradeSort" -> Some Automatic
  | "induction" -> Some Hypothesis
  | _ -> None

type t =
  | Theorem of string
  | Assumption
  | Grade_order
  | Filter_predicate
  | Filter_length
  | Linear_arithmetic
  | Forest_bound
  | Selection_prefix
  | Empty_forall
  | Bounded_forall
  | Bounded_exists
  | Exhaustive_match
  | Callback_domain
  | Sorted_subsequence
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
  | Positive_prefix
  | Complete_prefix
  | Prefix_extension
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

let name = function
  | Theorem name -> "theorem application: " ^ name
  | Assumption -> "local equality/assumption"
  | Grade_order -> "grade ordering + stable subsequence"
  | Filter_predicate -> "filter predicate"
  | Filter_length -> "filter length"
  | Linear_arithmetic -> "trusted cvc5/QF_LIA"
  | Forest_bound -> "parent vector powers and finite forest bound"
  | Selection_prefix -> "stable selection prefix"
  | Empty_forall -> "empty bounded forall"
  | Bounded_forall -> "bounded forall"
  | Bounded_exists -> "bounded exists"
  | Exhaustive_match -> "exhaustive match cases"
  | Callback_domain -> "guarded callback domain"
  | Sorted_subsequence -> "sorted stable subsequence"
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
  | Positive_prefix -> "exact integer positive-prefix extension"
  | Complete_prefix -> "complete prefix"
  | Prefix_extension -> "array prefix extension"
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
  | Inconsistent_premises -> "inconsistent induction premises"
  | Structured_completion -> "structured proof completion"
  | Termination -> "finite primitives, loop measures, established callback termination"

let dependencies = function
  | Linear_arithmetic -> [ "VC encoder"; "cvc5" ]
  | Update_frame | Scatter_frame | Borrowed_frame | Empty_prefix_frame | Disjunction | Equivalence
  | Positive_prefix | Complete_prefix | Array_extensionality | Bounded_forall | Bounded_exists
  | Natural_induction | Array_induction | Induction_hypothesis | Exhaustive_match | Prefix_extension
  | Selection_prefix | Inconsistent_premises | Forest_bound | Coordinate_congruence
  | Vacuous_implication | Callback_domain | Value_extensionality ->
      [ "proof rules"; "primitive contracts"; "VC encoder"; "cvc5" ]
  | Theorem _ | Assumption | Grade_order | Filter_predicate | Filter_length | Empty_forall
  | Sorted_subsequence | Conjunction | Shape_equality | Implication_introduction | Scoped_completion
  | Goal_identity | Chain_endpoints | Case_elimination | Structured_completion | Termination ->
      [ "proof rules"; "primitive contracts" ]
