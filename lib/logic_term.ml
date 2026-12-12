open Core
module IntMap = Map.Make (Int)
module IntSet = Set.Make (Int)

type expression =
  | N of Z.t
  | B of bool
  | V of int * typ
  (* Only a collection of indices constructs a new array with the index shape.
     The Index operation reads one element at a scalar or tuple coordinate. *)
  | Gather of expression * expression
  | Op of Proof_symbol.t * expression list
  (* Keep the checked body for source-domain checks after value normalization. *)
  | Closure of term * expression
  | Unknown of int

let rec substitute env = function
  | Closure (source, value) -> Closure (source, substitute env value)
  | V (id, _) as x -> Option.value (IntMap.find_opt id env) ~default:x
  | Gather (a, i) -> Gather (substitute env a, substitute env i)
  | Op (name, args) -> Op (name, List.map (substitute env) args)
  | x -> x
