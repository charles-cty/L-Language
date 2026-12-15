(** Checked program views. Only [check] constructs these nodes. *)
type dim = Known of Z.t | Symbol of int * string | Dynamic of int

type typ =
  | TypeParameter of int * string
  | Scalar of Syntax.scalar
  | Array of typ * dim list
  | Product of typ list
  | Record of string * typ list * dim list * (string * typ) list
  | Sum of string * typ list * (string * typ option) list
  | Function of typ list * typ * Effect_row.t
  | Ranked of int list * typ
  | Slice of Syntax.scalar * int * (int * bool) list
  | Capability of capability
  | Result of typ * typ
  | Bottom
  | Buffer of Syntax.scalar

and capability =
  | Reader of typ
  | Fail of typ
  | FileSystem
  | RegionScope
  | Declared of {
      family : string;
      arguments : typ list;
      operations : (string * typ * resumption) list;
    }

and resumption = Abort | Once of typ

type binding = private { uid : int; name : string; typ : typ; mutable_ : bool }
type operation_ref = File of Operator.file | Scoped_operation of int
type function_id = private { slot : int; spelling : string }

type term = private { id : int; typ : typ; node : node; span : Diagnostic.span }

and node = private
  | Number of Z.t
  | StringLiteral of string
  | Boolean of bool
  | Variable of binding
  | Vector of term list
  | Tuple of term list
  | RecordLiteral of string * (string * term) list
  | Unary of Operator.unary * term
  | Binary of Operator.binary * term * term
  | Primitive of Operator.primitive * term list
  | Rank of int list * term * term list
  | Call of function_id * term list
  | ProofApply of string * term list
  | Index of term * term
  | Conditional of term * term * term
  | Lambda of binding list * term
  | Quantify of Operator.quantifier * binding * term * term
  | Old of term
  | Resume of binding * term
  | ResumeScope of binding * term
  | Perform of binding * operation_ref * term list
  | Handle of binding * term * binding * term * (string * binding option * term) list
  | Constructor of bool * term
  | Projection of term * int
  | MatchResult of term * binding * term * binding * term
  | Variant of string * term option
  | MatchSum of term * (string * binding option * term) list
  | Block of statement list

and statement = private { operation : operation; span : Diagnostic.span }

and operation = private
  | Bind of binding * term
  | Set of binding * term
  | Return of term
  | Assert of term
  | Have of term * Syntax.proof_reference * (binding list * binding list * term list * term) option
  | HaveBlock of term * proof_block
  | Loop of term * term list * term option * statement list
  | Branch of term * statement list * statement list
  | Eval of term
  | Borrow of binding * term * binding * binding * statement list
  | BufferView of binding * binding * statement list
  | Region of binding * statement list
  | BufferScope of binding * term * statement list
  | Unpack of binding * binding * term

and proof_block = private {
  commands : Syntax.proof_command list;
  formulas : (Syntax.expr * term) list;
  applications : (Syntax.proof_reference * (binding list * binding list * term list * term)) list;
  bindings : binding list;
}

type function_decl = private {
  symbol : function_id;
  source : Syntax.function_decl;
  instances : binding list;
  parameters : binding list;
  dimensions : binding list;
  result : binding;
  witness : binding option;
  requires : term list;
  ensures : term list;
  failures : (binding * term) list;
  body : statement list;
}

type guard = private { at : Diagnostic.span; reason : string }

type call_obligation = private {
  call_id : int;
  at : Diagnostic.span;
  caller : function_id;
  callee : function_id;
  arguments : term list;
  context : term list;
}

type safety_obligation = private {
  site : int;
  at : Diagnostic.span;
  caller : function_id;
  reason : string;
  proposition : term;
  context : term list;
}

type t

type record_invariant = private {
  record : string;
  fields : binding list;
  dimensions : binding list;
  clauses : term list;
}

val record_invariants : t -> record_invariant list
val constructions : t -> (int * Diagnostic.span) list

type proof_obligation = private { at : Diagnostic.span; caller : function_id; claim : term }

val proofs : t -> proof_obligation list
val record_paths : t -> string -> (int list * int) list
val dimension_path : int -> typ -> (int list * int) option
val array_element : typ -> typ option
val source_type : Diagnostic.span -> typ -> Syntax.typ
val check : Syntax.program -> t
val check_interface : Syntax.program -> unit
val functions : t -> function_decl list
val function_at : t -> Diagnostic.span -> string
val reachable : t -> entry:string -> function_decl list
val function_by_id : t -> function_id -> function_decl
val syntax : t -> Syntax.program
val guards : t -> guard list
val calls : t -> call_obligation list
val call_types : t -> term -> typ list
val call_substitution : t -> term -> typ -> typ
val call_instances : t -> term -> binding list
val proof_application : t -> term -> binding list * binding list * term list * term
val map_effect_rows : (Effect_row.t -> Effect_row.t) -> typ -> typ
val map_dimensions : (dim -> dim) -> typ -> typ
val map_type_parameters : (int -> string -> typ) -> typ -> typ
val obligations : t -> safety_obligation list
val type_name : typ -> string
val numeric : Syntax.scalar -> bool
val element : typ -> Syntax.scalar option
val dimensions_of : typ -> dim list
val bool : typ
val unit : typ

type index_kind = Scalar_index | Coordinate of int | Index_array of dim list

val index_signature : typ -> typ -> (index_kind * typ) option
val children : term -> term list
val numeric_type : typ -> bool
val same_type : typ -> typ -> bool
val same_failure_type : typ -> typ -> bool
val capability_types : capability -> typ list
val effect_operations : typ -> (string * typ * resumption) list
val effect_signature : typ -> string -> (typ * resumption) option
val abortive_effect : typ -> bool
val resumable_effect : typ -> bool
val term_string : term -> string
val diagnostic_term : ?value:(binding -> string option) -> term -> string
