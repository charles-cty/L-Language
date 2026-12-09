open Core
module IntMap = Map.Make (Int)

type fact = { relation : string; fields : int list }

let collect p =
  let rows = ref [] in
  let add relation fields = rows := { relation; fields } :: !rows in
  let rec visit env t =
    let identity t =
      match t.node with
      | Variable b when not b.mutable_ -> Option.value (IntMap.find_opt b.uid env) ~default:b.uid
      | _ -> t.id
    in
    let out = identity t in
    let child x =
      ignore (visit env x);
      identity x
    in
    (match t.node with
    | Primitive ("grade", [ x ]) -> add "Grade" [ out; child x ]
    | Primitive ("compress", [ m; x ]) -> add "Filter" [ out; child x; child m ]
    | Primitive ("map", [ fn; x ]) -> add "Map" [ out; child x; child fn ]
    | Index (x, i) when match i.typ with Array _ -> true | _ -> false ->
        add "Gather" [ out; child x; child i ]
    | Index (x, i) | Binary (_, x, i) ->
        ignore (child x);
        ignore (child i)
    | Primitive (_, xs) | Vector xs | Tuple xs | Call (_, xs) ->
        List.iter (fun x -> ignore (child x)) xs
    | Unary (_, x) | Old x | Lambda (_, x) | Constructor (_, x) | Projection (x, _) ->
        ignore (child x)
    | MatchResult (x, _, a, _, b) -> List.iter (fun x -> ignore (child x)) [ x; a; b ]
    | Conditional (c, a, b) -> List.iter (fun x -> ignore (child x)) [ c; a; b ]
    | Quantify (_, _, d, b) ->
        ignore (child d);
        ignore (child b)
    | Perform (_, _, args) -> List.iter (fun x -> ignore (child x)) args
    | Handle (_, body, _, returned, _, clause) ->
        List.iter (fun x -> ignore (child x)) [ body; returned; clause ]
    | Number _ | StringLiteral _ | Boolean _ | Variable _ -> ());
    out
  in
  let rec block env body =
    List.fold_left
      (fun env s ->
        match s.operation with
        | Bind (b, x) ->
            let out = visit env x in
            if b.mutable_ then env else IntMap.add b.uid out env
        | Unpack (_, b, x) -> IntMap.add b.uid (visit env x) env
        | Set (_, x) | Return x | Assert x | Eval x ->
            ignore (visit env x);
            env
        | Branch (c, a, b) ->
            ignore (visit env c);
            ignore (block env a);
            ignore (block env b);
            env
        | Loop (c, _, _, body) ->
            ignore (visit env c);
            ignore (block env body);
            env
        | Borrow (_, cut, _, _, body) ->
            ignore (visit env cut);
            ignore (block env body);
            env)
      env body
  in
  List.iter (fun fn -> ignore (block IntMap.empty fn.body)) (Core.functions p);
  List.sort_uniq compare !rows

let relations = [ "Grade"; "Gather"; "Filter"; "Map" ]

let write directory p =
  if not (Sys.file_exists directory) then Unix.mkdir directory 0o700;
  let rows = collect p in
  List.iter
    (fun relation ->
      let out = open_out (Filename.concat directory (relation ^ ".facts")) in
      Fun.protect
        ~finally:(fun () -> close_out out)
        (fun () ->
          List.iter
            (fun fact ->
              if fact.relation = relation then
                Printf.fprintf out "%s\n" (String.concat "\t" (List.map string_of_int fact.fields)))
            rows))
    relations

let run ~rules ~directory p =
  write directory p;
  let executable = Option.value (Sys.getenv_opt "L_SOUFFLE") ~default:"souffle" in
  let args = [| executable; "-F"; directory; "-D"; directory; rules |] in
  let pid = Unix.create_process executable args Unix.stdin Unix.stdout Unix.stderr in
  match snd (Unix.waitpid [] pid) with
  | Unix.WEXITED 0 -> ()
  | _ -> failwith "Souffle analysis failed"
