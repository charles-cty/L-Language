(** Ordered scalar folds. Source names occur only in [definitions]; evaluators consume the algebra
    below. In particular a prefix reduction is NOT a scan: each prefix has its own ordered fold,
    including its intermediate domains. *)
type direction = Left | Right

type literal = Number of Z.t | Boolean of bool
type seed = Literal of literal | First
type t = { direction : direction; combine : Operator.lifted; seed : seed; stop : bool option }

type definition = {
  source : Operator.builtin;
  fold : t;
  prefixes : bool;
  native_ticks : bool;
      (** Preserve the existing backend's work accounting, independently of the value denotation.
          The interpreter charges the enclosing instruction. *)
}

let definitions =
  let numeric source combine seed prefixes =
    {
      source;
      fold = { direction = Right; combine; seed = Literal (Number seed); stop = None };
      prefixes;
      native_ticks = prefixes;
    }
  in
  let boolean source combine seed =
    {
      source;
      fold = { direction = Left; combine; seed = Literal (Boolean seed); stop = Some (not seed) };
      prefixes = false;
      native_ticks = true;
    }
  in
  let extremum source combine =
    {
      source;
      fold = { direction = Left; combine; seed = First; stop = None };
      prefixes = false;
      native_ticks = true;
    }
  in
  [
    numeric `Sum `Plus Z.zero false;
    numeric `Product `Times Z.one false;
    numeric `Sums `Plus Z.zero true;
    boolean `All `BoolAnd true;
    boolean `Any `BoolOr false;
    extremum `Minimum `Min;
    extremum `Maximum `Max;
  ]

let find source =
  match source with
  | #Operator.builtin as source ->
      List.find_opt (fun definition -> definition.source = source) definitions
  | _ -> None

(** [length] may select a prefix without constructing a temporary array. Callers supply checked
    scalar arithmetic, so a failing intermediate result stops the fold before any later operation. *)
let evaluate fold ~literal ~combine ~is_bool ~empty ~length ~get =
  let seed =
    match fold.seed with
    | Literal value -> literal value
    | First -> if length = 0 then empty () else get 0
  in
  let acc = ref seed and offset = ref 0 and stopped = ref false in
  while !offset < length && not !stopped do
    let index = match fold.direction with Left -> !offset | Right -> length - 1 - !offset in
    (acc :=
       match fold.direction with
       | Left -> combine fold.combine !acc (get index)
       | Right -> combine fold.combine (get index) !acc);
    stopped := Option.fold ~none:false ~some:(fun value -> is_bool value !acc) fold.stop;
    incr offset
  done;
  !acc
