open Diagnostic

(* A constructor must be saturated. Dimensions are indices, never types. *)
type t = Type | Dimension | Effect | Constraint | Row of t
type constructor = { inputs : t list; output : t }

let rec name = function
 | Type -> "Type" | Dimension -> "Nat index" | Effect -> "Effect"
 | Constraint -> "Constraint" | Row k -> "Row " ^ name k

let check at expected actual =
 if actual <> expected then error at "expected kind %s, found %s" (name expected) (name actual)

let apply at constructor args result =
 check at result constructor.output;
 if List.length args <> List.length constructor.inputs then error at "%s argument count mismatch" (name result);
 List.iter2 (check at) constructor.inputs args

let types count = List.init count (fun _ -> Type)
