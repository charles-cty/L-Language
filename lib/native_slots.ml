open Lower
module Names = Set.Make (String)
module Colors = Set.Make (Int)
module Bindings = Map.Make (String)

let rec names = function
  | Id name -> Names.singleton name
  | Int _ | Text _ -> Names.empty
  | Call (_, args) -> List.fold_left (fun found x -> Names.union found (names x)) Names.empty args
  | Field (x, _) | Address x | Not x | Void x -> names x
  | Subscript (a, b) | Binary (_, a, b) -> Names.union (names a) (names b)

let rec address_taken = function
  | Address value -> names value
  | Call (_, args) ->
      List.fold_left (fun found x -> Names.union found (address_taken x)) Names.empty args
  | Field (x, _) | Not x | Void x -> address_taken x
  | Subscript (a, b) | Binary (_, a, b) -> Names.union (address_taken a) (address_taken b)
  | Id _ | Int _ | Text _ -> Names.empty

type node = { uses : Names.t; defs : Names.t; mutable successors : int list }

(* Source names and compiler temporaries share value slots only when neither
   value is live on a CFG edge. Address-taken locals retain their own C storage
   because effect descriptors can refer to them after the taking expression. *)
let allocate_function (fn : Lower.fn) =
  let declared = ref Names.empty
  and pinned = ref Names.empty
  and identifiers = ref (Names.of_list fn.parameters) in
  let expression value =
    identifiers := Names.union !identifiers (names value);
    pinned := Names.union !pinned (address_taken value)
  in
  let rec collect body =
    List.iter
      (function
        | Declare (typ, name, value) ->
            identifiers := Names.add name !identifiers;
            if typ = "LValue" then declared := Names.add name !declared;
            Option.iter expression value
        | DeclareArray (_, name, _) -> identifiers := Names.add name !identifiers
        | Assign (a, b) ->
            expression a;
            expression b
        | Eval x | Return x -> expression x
        | If (c, a, b) ->
            expression c;
            collect a;
            collect b
        | While (c, body) ->
            expression c;
            collect body
        | For (index, n, body) ->
            identifiers := Names.add index !identifiers;
            expression n;
            collect body
        | Scope body -> collect body
        | Break | Label _ | Goto _ -> ())
      body
  in
  collect fn.body;
  let candidates = Names.diff !declared !pinned in
  if Names.is_empty candidates then fn
  else
    let nodes = Hashtbl.create 128
    and next = ref 0
    and labels = Hashtbl.create 16
    and jumps = ref [] in
    let emit uses defs successors =
      let id = !next in
      incr next;
      Hashtbl.add nodes id
        { uses = Names.inter uses candidates; defs = Names.inter defs candidates; successors };
      id
    in
    let edge = function None -> [] | Some node -> [ node ] in
    let rec block body next break_to =
      List.fold_right (fun statement next -> Some (build statement next break_to)) body next
    and build statement next break_to =
      match statement with
      | Scope body -> (
          match block body next break_to with
          | Some node -> node
          | None -> emit Names.empty Names.empty [])
      | If (c, yes, no) ->
          emit (names c) Names.empty
            (List.sort_uniq Int.compare
               (edge (block yes next break_to) @ edge (block no next break_to)))
      | While (c, body) | For (_, c, body) ->
          let header = emit (names c) Names.empty [] in
          let body = block body (Some header) next in
          (Hashtbl.find nodes header).successors <-
            List.sort_uniq Int.compare (edge body @ edge next);
          header
      | Break -> emit Names.empty Names.empty (edge break_to)
      | Return value -> emit (names value) Names.empty []
      | Goto label ->
          let node = emit Names.empty Names.empty [] in
          jumps := (node, label) :: !jumps;
          node
      | Label label ->
          let node = emit Names.empty Names.empty (edge next) in
          Hashtbl.add labels label node;
          node
      | Declare (_, name, value) ->
          emit (Option.fold ~none:Names.empty ~some:names value) (Names.singleton name) (edge next)
      | DeclareArray _ -> emit Names.empty Names.empty (edge next)
      | Assign (Id name, value) -> emit (names value) (Names.singleton name) (edge next)
      | Assign (target, value) ->
          emit (Names.union (names target) (names value)) Names.empty (edge next)
      | Eval value -> emit (names value) Names.empty (edge next)
    in
    ignore (block fn.body None None);
    List.iter
      (fun (node, label) -> (Hashtbl.find nodes node).successors <- [ Hashtbl.find labels label ])
      !jumps;
    let graph = Array.init !next (Hashtbl.find nodes) in
    let live_in = Array.make !next Names.empty and live_out = Array.make !next Names.empty in
    let changed = ref true in
    while !changed do
      changed := false;
      Array.iteri
        (fun i node ->
          let after =
            List.fold_left
              (fun live next -> Names.union live live_in.(next))
              Names.empty node.successors
          in
          let before = Names.union node.uses (Names.diff after node.defs) in
          if not (Names.equal after live_out.(i) && Names.equal before live_in.(i)) then
            changed := true;
          live_out.(i) <- after;
          live_in.(i) <- before)
        graph
    done;
    let conflicts = Hashtbl.create (Names.cardinal candidates) in
    Names.iter (fun name -> Hashtbl.add conflicts name Names.empty) candidates;
    let clique values =
      Names.iter
        (fun name ->
          Hashtbl.replace conflicts name
            (Names.union (Hashtbl.find conflicts name) (Names.remove name values)))
        values
    in
    Array.iteri
      (fun i node ->
        clique live_in.(i);
        clique (Names.union node.defs live_out.(i)))
      graph;
    let order =
      Names.elements candidates
      |> List.sort (fun a b ->
             let comparison =
               Int.compare
                 (Names.cardinal (Hashtbl.find conflicts b))
                 (Names.cardinal (Hashtbl.find conflicts a))
             in
             if comparison = 0 then String.compare a b else comparison)
    in
    let assignments =
      List.fold_left
        (fun assigned name ->
          let used =
            Names.fold
              (fun other used ->
                match Bindings.find_opt other assigned with
                | None -> used
                | Some color -> Colors.add color used)
              (Hashtbl.find conflicts name) Colors.empty
          in
          let rec choose color = if Colors.mem color used then choose (color + 1) else color in
          Bindings.add name (choose 0) assigned)
        Bindings.empty order
    in
    Names.iter
      (fun name ->
        Names.iter
          (fun other ->
            if Bindings.find name assignments = Bindings.find other assignments then
              invalid_arg "interfering native values share a slot")
          (Hashtbl.find conflicts name))
      candidates;
    let count = Bindings.fold (fun _ color count -> max count (color + 1)) assignments 0 in
    let rec pool_name index =
      let name = "valueSlots" ^ string_of_int index in
      if Names.mem name !identifiers then pool_name (index + 1) else name
    in
    let pool = pool_name 0 in
    let cell color = Subscript (Id pool, Int (Z.of_int color)) in
    let rec rewrite = function
      | Id name as value -> (
          match Bindings.find_opt name assignments with Some color -> cell color | None -> value)
      | (Int _ | Text _) as value -> value
      | Call (name, args) -> Call (name, List.map rewrite args)
      | Field (value, name) -> Field (rewrite value, name)
      | Subscript (a, b) -> Subscript (rewrite a, rewrite b)
      | Binary (op, a, b) -> Binary (op, rewrite a, rewrite b)
      | Address x -> Address (rewrite x)
      | Not x -> Not (rewrite x)
      | Void x -> Void (rewrite x)
    in
    let rec statements body =
      List.concat_map
        (function
          | Declare (_, name, value) when Bindings.mem name assignments -> (
              match value with
              | None -> []
              | Some value -> [ Assign (cell (Bindings.find name assignments), rewrite value) ])
          | Declare (typ, name, value) -> [ Declare (typ, name, Option.map rewrite value) ]
          | DeclareArray _ as statement -> [ statement ]
          | Assign (a, b) -> [ Assign (rewrite a, rewrite b) ]
          | Eval x -> [ Eval (rewrite x) ]
          | Return x -> [ Return (rewrite x) ]
          | If (c, a, b) -> [ If (rewrite c, statements a, statements b) ]
          | While (c, body) -> [ While (rewrite c, statements body) ]
          | For (index, n, body) -> [ For (index, rewrite n, statements body) ]
          | Scope body -> [ Scope (statements body) ]
          | (Break | Label _ | Goto _) as statement -> [ statement ])
        body
    in
    { fn with body = DeclareArray ("LValue", pool, count) :: statements fn.body }

let allocate (program : Lower.program) =
  { program with functions = List.map allocate_function program.functions }
