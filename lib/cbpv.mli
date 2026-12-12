type dispatch = private
  | External_file of Operator.file
  | Scoped of { ordinal : int; request : Core.typ; protocol : Core.resumption }

type value = private { typ : Core.typ; form : value_form }
(** Normalized execution view of checked Core. Constructors are read-only. *)

and value_form = private
  | Number of Z.t
  | Boolean of bool
  | Unit
  | Variable of Core.binding
  | Temporary of int
  | Thunk of Core.binding list * computation

and computation = private {
  source : int;
  typ : Core.typ;
  span : Diagnostic.span;
  operation : operation;
}

and operation = private
  | Return of value
  | Bind of int * computation * computation
  | Execute of instruction
  | Case of value * computation * computation
  | MatchResult of value * Core.binding * computation * Core.binding * computation
  | MatchSum of value * (string * Core.binding option * computation) list
  | Quantify of Operator.quantifier * Core.binding * value * computation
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
  | Constructor of bool * value
  | Variant of string * value option
  | Projection of value * int
  | Unary of Operator.unary * value
  | Binary of Operator.eager * value * value
  | Index of value * value
  | Primitive of Operator.primitive * value list
  | Rank of int list * value * value list
  | Call of Core.function_id * Core.binding list * Core.typ list * value list
  | Perform of Core.binding * dispatch * value list

type t

val normalize : Core.t -> t
val find : t -> Core.term -> computation
val format : Format.formatter -> computation -> unit
val captures : ?types:Core.typ list -> Core.binding list -> computation -> (int * Core.typ) list
