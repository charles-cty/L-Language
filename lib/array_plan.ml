(** Instructions refer to already evaluated arguments. A span denotes a half-open subrange,
    enumerated in either direction. The indexing schedules do not allocate intermediate arrays in
    the language heap. *)
type 'a bound = Start | End | Cut of 'a

type 'a span = { input : 'a; lo : 'a bound; hi : 'a bound; backwards : bool }
type projection = Position | Element
type writes = Singleton | Batch

type 'a plan =
  | Spans of 'a span list
  | Axes of 'a option * 'a
  | Filter of 'a * 'a
  | Choose of 'a * 'a * 'a
  | Overlay of writes * 'a * 'a * 'a
  | Stable of projection * 'a
  | Adjacent of 'a

type definition = { source : Operator.builtin; plan : int plan }

let full input = { input; lo = Start; hi = End; backwards = false }

let definitions =
  let make source plan = { source; plan } in
  [
    make `Concat (Spans [ full 0; full 1 ]);
    make `Take (Spans [ { (full 1) with hi = Cut 0 } ]);
    make `Drop (Spans [ { (full 1) with lo = Cut 0 } ]);
    make `Reverse (Spans [ { (full 0) with backwards = true } ]);
    make `Transpose (Axes (None, 0));
    make `PermuteAxes (Axes (Some 0, 1));
    make `Compress (Filter (0, 1));
    make `Select (Choose (0, 1, 2));
    make `Update (Overlay (Singleton, 0, 1, 2));
    make `Scatter (Overlay (Batch, 0, 1, 2));
    make `Grade (Stable (Position, 0));
    make `Sort (Stable (Element, 0));
    make `Sorted (Adjacent 0);
  ]

let find = function
  | #Operator.builtin as source -> List.find_opt (fun d -> d.source = source) definitions
  | _ -> None

let append d = d.plan = Spans [ full 0; full 1 ]

let bind d values =
  let get = List.nth values in
  let bound = function Cut i -> Cut (get i) | Start -> Start | End -> End in
  let span s = { input = get s.input; lo = bound s.lo; hi = bound s.hi; backwards = s.backwards } in
  match d.plan with
  | Spans ss -> Spans (List.map span ss)
  | Axes (order, x) -> Axes (Option.map get order, get x)
  | Overlay (kind, x, i, v) -> Overlay (kind, get x, get i, get v)
  | Filter (m, x) -> Filter (get m, get x)
  | Choose (m, x, y) -> Choose (get m, get x, get y)
  | Stable (p, x) -> Stable (p, get x)
  | Adjacent x -> Adjacent (get x)

let name d =
  match d.plan with
  | Spans _ -> "spans"
  | Axes _ -> "axes"
  | Overlay _ -> "overlay"
  | Filter _ -> "filter"
  | Choose _ -> "choose"
  | Stable _ -> "stable"
  | Adjacent _ -> "adjacent"

(** Bounds and aggregate size are established before allocating the output. [cut] validates the
    scalar before converting to a machine index. *)
let spans ~vector ~cut ~limit ~overflow ~allocate ~empty pieces =
  let prepare s =
    let data = vector s.input in
    let n = Array.length data in
    let bound = function Start -> 0 | End -> n | Cut k -> cut k n in
    let lo = bound s.lo and hi = bound s.hi in
    (data, lo, hi - lo, s.backwards)
  in
  let pieces = List.map prepare pieces in
  let size =
    List.fold_left
      (fun offset (_, _, length, _) ->
        if length < 0 || (offset > 0 && length > limit - offset) then overflow ();
        offset + length)
      0 pieces
  in
  allocate size;
  let output = Array.make size empty in
  let write offset (data, lo, length, backwards) =
    if backwards then
      for i = 0 to length - 1 do
        output.(offset + i) <- data.(lo + length - 1 - i)
      done
    else Array.blit data lo output offset length;
    offset + length
  in
  ignore (List.fold_left write 0 pieces);
  output

let overlay ~offset ~duplicate ~allocate ~batch data indices values =
  let offsets = Array.map offset indices in
  (if batch then
     let seen = Hashtbl.create (Array.length offsets) in
     Array.iter
       (fun i ->
         if Hashtbl.mem seen i then duplicate ();
         Hashtbl.add seen i ())
       offsets);
  allocate (Array.length data);
  let out = Array.copy data in
  Array.iteri (fun i index -> out.(index) <- values.(i)) offsets;
  out

let stable ~compare ~position projection xs =
  let order = Array.init (Array.length xs) Fun.id in
  Array.stable_sort (fun i j -> compare xs.(i) xs.(j)) order;
  Array.map (match projection with Position -> position | Element -> Array.get xs) order

let adjacent ~compare xs =
  let rec loop i = i >= Array.length xs || (compare xs.(i - 1) xs.(i) <= 0 && loop (i + 1)) in
  loop 1

let reindex ~invalid ~allocate shape elements order =
  let rank = List.length shape in
  if List.sort compare order <> List.init rank Fun.id then invalid ();
  let source = Array.of_list shape in
  let target = List.map (Array.get source) order in
  let axes = Array.of_list order and dims = Array.of_list target in
  allocate (Array.length elements);
  let coords = Array.make rank 0 in
  let read index =
    let remaining = ref index in
    for axis = rank - 1 downto 0 do
      coords.(axes.(axis)) <- !remaining mod dims.(axis);
      remaining := !remaining / dims.(axis)
    done;
    let offset = ref 0 in
    for axis = 0 to rank - 1 do
      offset := (!offset * source.(axis)) + coords.(axis)
    done;
    elements.(!offset)
  in
  (target, Array.init (Array.length elements) read)
