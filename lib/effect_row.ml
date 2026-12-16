(* Scoped labels retain their identity. Rows are multisets: extending a row
   with an already present label does not silently erase an effect layer. *)
type label = int * string

type t = { labels : label list; tail : variable option }
and variable = { id : int; name : string; rigid : bool; mutable link : t option }

exception Mismatch of string

let counter = ref 0
let empty = { labels = []; tail = None }

let fresh ?(rigid = false) name =
  incr counter;
  { labels = []; tail = Some { id = !counter; name; rigid; link = None } }

let make ?tail labels = { labels = List.sort compare labels; tail }

let rec normalize row =
  match row.tail with
  | Some { link = Some next; _ } ->
      let next = normalize next in
      make ?tail:next.tail (row.labels @ next.labels)
  | _ -> make ?tail:row.tail row.labels

let occurs id row = match (normalize row).tail with Some v -> v.id = id | None -> false

let bind v row =
  let row = normalize row in
  if row.labels = [] && match row.tail with Some w -> w.id = v.id | None -> false then ()
  else if v.rigid then raise (Mismatch ("cannot specialize effect-row parameter " ^ v.name))
  else if occurs v.id row then raise (Mismatch "infinite effect row")
  else v.link <- Some row

let difference left right =
  let rec take label before = function
    | [] -> None
    | x :: xs when fst x = fst label -> Some (List.rev_append before xs)
    | x :: xs -> take label (x :: before) xs
  in
  List.fold_left
    (fun (extra, right) label ->
      match take label [] right with Some right -> (extra, right) | None -> (label :: extra, right))
    ([], right) left

let same_tail a b =
  match (a, b) with None, None -> true | Some a, Some b -> a.id = b.id | _ -> false

let unify a b =
  let a = normalize a and b = normalize b in
  let left, right = difference a.labels b.labels in
  if left = [] && right = [] && same_tail a.tail b.tail then ()
  else
    match (a.tail, b.tail) with
    | None, None -> raise (Mismatch "different closed effect rows")
    | Some v, None when left = [] -> bind v (make right)
    | None, Some v when right = [] -> bind v (make left)
    | Some v, Some w when v.id = w.id -> raise (Mismatch "infinite effect row")
    | Some v, Some w when left = [] && right = [] ->
        if v.rigid then bind w (make ~tail:v []) else bind v (make ~tail:w [])
    | Some v, Some w when (not v.rigid) && not w.rigid ->
        let shared = (fresh "row").tail in
        bind v (make ?tail:shared right);
        bind w (make ?tail:shared left)
    | Some v, Some w when left = [] && not v.rigid -> bind v (make ~tail:w right)
    | Some v, Some w when right = [] && not w.rigid -> bind w (make ~tail:v left)
    | _ -> raise (Mismatch "effect row is missing a required effect")

(* Introduce a fresh remainder only for an inferred lambda or a use of
   its local scheme. Preserve any tail inherited from the environment. *)
let open_inferred row =
  let row = normalize row in
  match row.tail with None -> { row with tail = (fresh "effect").tail } | Some _ -> row

(* A computation can leave permissions unused. This check is read-only and
   cannot solve a row variable or coerce one function type to another. *)
let check_allowed actual allowed =
  let actual = normalize actual and allowed = normalize allowed in
  let extra, _ = difference actual.labels allowed.labels in
  if extra <> [] then raise (Mismatch "effect is not permitted by the declared row");
  if actual.tail <> None && not (same_tail actual.tail allowed.tail) then
    raise (Mismatch "open effect row is not permitted here")

let union a b =
  let a = normalize a and b = normalize b in
  let extra, _ = difference b.labels a.labels in
  let tail =
    match (a.tail, b.tail) with
    | None, t | t, None -> t
    | Some x, Some y when x.id = y.id -> Some x
    | Some x, Some y ->
        unify (make ~tail:x []) (make ~tail:y []);
        (normalize a).tail
  in
  make ?tail (a.labels @ extra)

let remove id row =
  let row = normalize row in
  let rec remove = function
    | [] -> []
    | (uid, _) :: xs when uid = id -> xs
    | x :: xs -> x :: remove xs
  in
  { row with labels = remove row.labels }

let is_empty row =
  let row = normalize row in
  row.labels = [] && row.tail = None

let contains id row = List.exists (fun (uid, _) -> uid = id) (normalize row).labels

let map_labels f row =
  let row = normalize row in
  (* Aliasing two instance parameters identifies their permissions. Repeated
     layers of the same original label retain their multiplicity. *)
  let groups =
    List.fold_left
      (fun groups label ->
        let target = f label in
        let old = Option.value (List.assoc_opt target groups) ~default:[] in
        let count = 1 + Option.value (List.assoc_opt label old) ~default:0 in
        (target, (label, count) :: List.remove_assoc label old) :: List.remove_assoc target groups)
      [] row.labels
  in
  let labels =
    List.concat_map
      (fun (label, counts) ->
        List.init (List.fold_left (fun n (_, m) -> max n m) 0 counts) (fun _ -> label))
      groups
  in
  make ?tail:row.tail labels

let instantiate variables row =
  let row = normalize row in
  match row.tail with
  | Some v when List.mem_assoc v.id variables ->
      let replacement = normalize (List.assoc v.id variables) in
      make ?tail:replacement.tail (row.labels @ replacement.labels)
  | _ -> row

let flexible_tail row =
  match (normalize row).tail with Some v when not v.rigid -> Some v | _ -> None

let close row = Option.iter (fun v -> bind v empty) (flexible_tail row)

let to_string row =
  let row = normalize row in
  "{"
  ^ String.concat "," (List.map snd row.labels)
  ^ (match row.tail with None -> "" | Some v -> "|" ^ v.name)
  ^ "}"
