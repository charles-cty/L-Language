(** Checked program views. Only [check] constructs these nodes. *)
type dim = Known of Z.t | Symbol of int * string | Dynamic of int

type typ =
  | TypeParameter of int * string
  | Scalar of Syntax.scalar
  | Array of typ * dim list
  | Product of typ list
  | Record of string * typ list * dim list * (string * typ) list
  | Sum of string * typ list * (string * typ option) list
  | AffineFunction of typ list * typ * Effect_row.t
  | Function of typ list * typ * Effect_row.t
  | Ranked of int list * typ
  | Storage of typ * Storage.authority
  | Capability of capability
  | Bottom

and capability =
  | RegionScope
  | Store of typ
  | Declared of {
      family : string;
      arguments : typ list;
      operations : (string * typ * resumption) list;
    }

and resumption = Abort | Once of typ

type binding = private { uid : int; name : string; typ : typ; mutable_ : bool }
type operation_ref = Host_operation of Host.operation | Scoped_operation of int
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
  | ResumeScope of binding * bool * term
  | Perform of binding * operation_ref * term list
  | Handle of binding * term * binding * term * (string * binding option * term) list
  | Projection of term * int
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
  | Lend of binding * (term, binding) Storage.partition * statement list
  | Region of binding * term option * statement list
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
  row : Effect_row.t;
  instances : binding list;
  parameters : binding list;
  dimensions : binding list;
  result : binding;
  witness : binding option;
  requires : term list;
  ensures : term list;
  operation_conditions : (((binding * string) * binding) * term) list;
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

type 'a handler_contract = {
  private_state : binding option;
  handler_invariants : 'a list;
  answer_condition : (binding * 'a) option;
}

type operation_contract = private {
  type_parameters : int list;
  state_parameter : binding option;
  request_condition : (binding * term) option;
  response_condition : (binding * binding * term) option;
  footprint : Syntax.operation_footprint;
}

val handler_contracts : t -> (int * term handler_contract) list
val operation_contracts : t -> ((string * string) * operation_contract) list
val constructions : t -> (int * Diagnostic.span) list

type proof_obligation = private { at : Diagnostic.span; caller : function_id; claim : term }

val proofs : t -> proof_obligation list
val record_paths : t -> string -> (int list * int) list
val dimension_path : int -> typ -> (int list * int) option
val array_element : typ -> typ option
val source_type : Diagnostic.span -> typ -> Syntax.typ
val check : Syntax.program -> t
val check_interface : Syntax.program -> unit
val total_arrow : typ -> bool
val finite_arrow : typ -> bool
val observes_storage : function_decl -> bool
val functions : t -> function_decl list
val function_at : t -> Diagnostic.span -> string
val reachable : t -> entry:string -> function_decl list
val linked : t -> function_decl list
val function_by_id : t -> function_id -> function_decl
val syntax : t -> Syntax.program
val check_copy_exports : t -> unit
val guards : t -> guard list
val calls : t -> call_obligation list
val callback_contracts : t -> (Diagnostic.span * function_id) list
val call_types : t -> term -> typ list
val call_effects : t -> int -> Effect_row.t
val checks_closure : t -> int -> bool
val has_checked_closures : t -> bool
val call_substitution : t -> term -> typ -> typ
val call_instances : t -> term -> binding list
val proof_application : t -> term -> binding list * binding list * term list * term
val map_effect_rows : (Effect_row.t -> Effect_row.t) -> typ -> typ
val map_dimensions : (dim -> dim) -> typ -> typ
val map_type_parameters : (int -> string -> typ) -> typ -> typ
val map_term_types : (typ -> typ) -> term -> term
val at_span : Diagnostic.span -> term -> term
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

module Normal : sig
  type checked = t

  module Block : sig
    type 'a application = binding list * binding list * 'a list * 'a

    type 'a proof = private {
      commands : Syntax.proof_command list;
      formulas : (Syntax.expr * 'a) list;
      applications : (Syntax.proof_reference * 'a application) list;
      bindings : binding list;
    }

    type 'a statement = private { operation : 'a operation; span : Diagnostic.span }

    and 'a operation = private
      | Bind of binding * 'a
      | Set of binding * 'a
      | Return of 'a
      | Assert of 'a
      | Have of 'a * Syntax.proof_reference * 'a application option
      | HaveBlock of 'a * 'a proof
      | Loop of 'a * 'a list * 'a option * 'a statement list
      | Branch of 'a * 'a statement list * 'a statement list
      | Eval of 'a
      | Lend of binding * ('a, binding) Storage.partition * 'a statement list
      | Region of binding * 'a option * 'a statement list
      | Unpack of binding * binding * 'a
  end

  type dispatch = private
    | External of Host.operation
    | Scoped of { ordinal : int; request : typ; protocol : resumption }

  type value_type =
    | Data of typ
    | U of typ list * computation_type * Effect_row.t
    | U1 of typ list * computation_type * Effect_row.t

  and computation_type = F of value_type

  type value = private {
    id : int;
    at : Diagnostic.span;
    producer : computation option;
    typ : typ;
    form : value_form;
  }

  and value_form = private
    | Number of Z.t
    | Boolean of bool
    | Unit
    | Variable of binding
    | Temporary of int
    | Thunk of binding list * computation

  and computation = private {
    source : int;
    ctype : computation_type;
    span : Diagnostic.span;
    operation : operation;
  }

  and operation = private
    | Return of value
    | Bind of int * computation * computation
    | Execute of instruction
    | Case of [ `And | `Or | `Implies | `If ] * value * computation * computation
    | MatchSum of value * (string * binding option * computation) list
    | Quantify of Operator.quantifier * binding * value * computation
    | Block of computation Block.statement list
    | ResumeScope of binding * bool * computation
    | Snapshot of computation
    | Handle of
        binding * computation * binding * computation * (string * binding option * computation) list

  and instruction = private
    | Read of binding
    | Text of string
    | Vector of value list
    | Tuple of value list
    | Record of string * (string * value) list
    | Variant of string * value option
    | Projection of value * int
    | Unary of Operator.unary * value
    | Binary of Operator.eager * value * value
    | Index of value * value
    | Force of value * value list
    | Primitive of Operator.primitive * value list
    | Access of Container.definition * value list
    | Construct of Array_plan.definition * value list
    | Rank of int list * value * value list
    | Call of function_id * binding list * typ list * value list
    | Resume of binding * value
    | Perform of binding * dispatch * value list

  type statement = computation Block.statement

  type function_decl = private {
    symbol : function_id;
    source : Syntax.function_decl;
    row : Effect_row.t;
    instances : binding list;
    parameters : binding list;
    dimensions : binding list;
    result : binding;
    witness : binding option;
    requires : computation list;
    ensures : computation list;
    operation_conditions : (((binding * string) * binding) * computation) list;
    body : statement list;
  }

  type t

  val functions : t -> function_decl list
  val function_by_id : t -> function_id -> function_decl
  val syntax : t -> Syntax.program
  val reachable : t -> entry:string -> function_decl list
  val reachable_from : t -> function_id list -> function_decl list
  val function_at : t -> Diagnostic.span -> string
  val record_paths : t -> string -> (int list * int) list
  val value_type : value -> value_type
  val result_type : computation -> typ
  val validate_program : t -> unit
  val readback : t -> checked
  val origin : computation -> term
  val site : value -> term
  val application : computation Block.application -> binding list * binding list * term list * term
  val proof : computation Block.proof -> proof_block
  val body : t -> function_id -> statement list
  val operands : instruction -> value list
  val children : computation -> computation list
  val block_roots : statement list -> computation list
  val logical_block : statement list -> bool
  val has_effects : computation -> bool

  (* Logical terms use the same normalization with erased call metadata. *)
  val specification : term -> computation
  val normalize : checked -> t
  val find : t -> term -> computation
  val format : Format.formatter -> computation -> unit
  val captures : ?types:typ list -> binding list -> computation -> (int * typ) list
  val transfers : computation -> bool
  val indirect_resumption : computation -> bool
  val tail_response : computation -> computation option
  val tail_resumptions : computation list -> int list
  val protocol : binding -> dispatch -> int * typ * resumption * Host.operation option
end
