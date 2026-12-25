open Cbpv

type plan = Copy | Initialize | Consume of int

let scalar = function Core.Scalar (Nat | I64 | Bool) -> true | _ -> false
let vector = function Core.Array (t, [ _ ]) -> scalar t | _ -> false

(* Each node in a private vector tree has its own allocation. Only scalar
   leaves and rank-one vectors can participate in recursive early release. *)
let rec managed = function Core.Array (t, [ _ ]) -> scalar t || managed t | _ -> false

(* ANF evaluates the operands before the update. Track paths from the old
   binding. Once the first leaf changes, accept only updates that put the
   resulting child back at exactly its original path, up to the root. *)
let final_update (binding : Core.binding) (rhs : computation) =
  let path paths (v : value) =
    match v.form with Temporary uid -> List.assoc_opt uid paths | _ -> None
  in
  let index (v : value) =
    match (v.form, v.producer) with
    | Number n, _ -> Some (`Literal n)
    | Variable b, _ | Temporary _, Some { operation = Execute (Read b); _ } -> Some (`Binding b.uid)
    | _ -> None
  in
  let rec check paths pending (c : computation) =
    let step, rest =
      match c.operation with Bind (uid, step, body) -> (step, Some (uid, body)) | _ -> (c, None)
    in
    match (step.operation, rest, pending) with
    | Execute (Read b), Some (uid, body), None when b.uid = binding.uid ->
        check ((uid, []) :: paths) None body
    | Execute (Read _ | Unary _ | Binary _ | Index _), Some (_, body), None
      when scalar (result_type step) ->
        check paths None body
    | Execute (Index (v, i)), Some (uid, body), None -> (
        match (path paths v, index i) with
        | Some p, Some i -> check ((uid, i :: p) :: paths) None body
        | _ -> false)
    | Execute (Construct ({ source = `Update; _ }, [ v; i; item ])), _, _ -> (
        match path paths v with
        | None -> false
        | Some p -> (
            let matches =
              match (pending, item.form) with
              | None, _ -> scalar item.typ
              | Some (uid, child :: parent), Temporary id ->
                  uid = id && parent = p && index i = Some child
              | _ -> false
            in
            matches
            &&
            match rest with
            | None -> p = []
            | Some (uid, body) -> p <> [] && check paths (Some (uid, p)) body))
    | _ -> false
  in
  check [] None rhs

let rec producer (c : computation) =
  match c.operation with
  | Bind (_, _, body) -> producer body
  | Execute (Vector _ | Primitive (`Iota, _) | Construct _) -> Initialize
  | _ -> Copy

let assignment (binding : Core.binding) (rhs : computation) =
  if managed binding.typ && final_update binding rhs then Consume binding.uid
  else if vector binding.typ then producer rhs
  else Copy

(* Normalization binds a fresh temporary for each non-value operand.
   Follow index projections to the consuming observation. A subarray
   returned as a value still needs an independent copy. *)
let rec observes uid (body : computation) =
  let source (v : value) = match v.form with Temporary id -> id = uid | _ -> false in
  let step, rest =
    match body.operation with
    | Bind (child, step, rest) -> (step, Some (child, rest))
    | _ -> (body, None)
  in
  match (step.operation, rest) with
  | Execute (Primitive ((`Size | `RankOf | `Shape), [ v ])), _ -> source v
  | Execute (Index (v, _)), _ when source v ->
      scalar (result_type step)
      || Option.fold ~none:false ~some:(fun (child, rest) -> observes child rest) rest
  | Execute (Projection (v, _)), _ when source v ->
      scalar (result_type step)
      || Option.fold ~none:false ~some:(fun (child, rest) -> observes child rest) rest
  | Execute (Read _), Some (_, rest) when scalar (result_type step) -> observes uid rest
  | _ -> false
