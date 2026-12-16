module Block : sig
  type 'a statement = private { operation : 'a operation; span : Diagnostic.span }

  and 'a operation = private
    | Bind of Core.binding * 'a
    | Set of Core.binding * 'a
    | Return of 'a
    | Assert of 'a
    | Have of
        Core.term
        * Syntax.proof_reference
        * (Core.binding list * Core.binding list * Core.term list * Core.term) option
    | HaveBlock of Core.term * Core.proof_block
    | Loop of 'a * Core.term list * Core.term option * 'a statement list
    | Branch of 'a * 'a statement list * 'a statement list
    | Eval of 'a
    | Borrow of Core.binding * 'a * Core.binding * Core.binding * 'a statement list
    | BufferView of Core.binding * Core.binding * 'a statement list
    | Region of Core.binding * 'a statement list
    | BufferScope of Core.binding * 'a * 'a statement list
    | Unpack of Core.binding * Core.binding * 'a
end

type dispatch = private
  | External of Host.operation
  | Scoped of { ordinal : int; request : Core.typ; protocol : Core.resumption }

type value = private { site : Core.term; typ : Core.typ; form : value_form }
(** Normalized execution view of checked Core. Constructors are read-only. *)

and value_form = private
  | Number of Z.t
  | Boolean of bool
  | Unit
  | Variable of Core.binding
  | Temporary of int
  | Thunk of Core.binding list * computation

and computation = private {
  origin : Core.term;
  source : int;
  typ : Core.typ;
  span : Diagnostic.span;
  operation : operation;
}

and operation = private
  | Return of value
  | Bind of int * computation * computation
  | Execute of instruction
  | Case of [ `And | `Or | `Implies | `If ] * value * computation * computation
  | MatchSum of value * (string * Core.binding option * computation) list
  | Quantify of Operator.quantifier * Core.binding * value * computation
  | Block of computation Block.statement list
  | ResumeScope of Core.binding * computation
  | Snapshot of computation
  | Handle of
      Core.binding
      * computation
      * Core.binding
      * computation
      * (string * Core.binding option * computation) list

and instruction = private
  | Read of Core.binding
  | Text of string
  | Vector of value list
  | Tuple of value list
  | Record of string * (string * value) list
  | Variant of string * value option
  | Projection of value * int
  | Unary of Operator.unary * value
  | Binary of Operator.eager * value * value
  | Index of value * value
  | Primitive of Operator.primitive * value list
  | Reduce of Reduction.definition * value
  | Rank of int list * value * value list
  | Call of Core.function_id * Core.binding list * Core.typ list * value list
  | Resume of Core.binding * value
  | Perform of Core.binding * dispatch * value list

type statement = computation Block.statement
type t

val body : t -> Core.function_id -> statement list
val operands : instruction -> value list
val children : computation -> computation list
val block_roots : statement list -> computation list
val logical_block : statement list -> bool
val has_effects : computation -> bool

(* Logical terms use the same normalization with erased call metadata. *)
val specification : Core.term -> computation
val normalize : Core.t -> t
val find : t -> Core.term -> computation
val format : Format.formatter -> computation -> unit
val captures : ?types:Core.typ list -> Core.binding list -> computation -> (int * Core.typ) list
val tail_response : computation -> computation option
val tail_resumptions : computation list -> int list
val protocol : Core.binding -> dispatch -> int * Core.typ * Core.resumption * Host.operation option
