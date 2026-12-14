type result = Unsat | Sat | Unknown of string

let queries = ref 0
let query_count () = !queries
let executable = Certificate.solver
let timeouts = ref 0
let timeout_count () = !timeouts
let debug_script = ref (fun (_ : string) -> ())
let set_debug_script callback = debug_script := callback

let timeout () =
  incr timeouts;
  Unknown "timeout"

module Scripts = Set.Make (String)

let capture = ref None
let replay_queries = ref None
let begin_capture () = capture := Some Scripts.empty
let end_capture () = capture := None

let use_certificates ~directory =
  replay_queries := Some (Scripts.of_list (Certificate.load ~directory))

let use_solver () = replay_queries := None
let certificate_mode () = Option.is_some !replay_queries || Option.is_some !capture
let proof_cache = ref None
let cache_hits = ref 0
let proof_cache_hits () = !cache_hits

let use_proof_cache ~directory =
  if not (Sys.file_exists directory) then Unix.mkdir directory 0o700;
  if not (Sys.is_directory directory) then failwith "proof cache must be a directory";
  cache_hits := 0;
  proof_cache := Some directory

let cached_query script =
  match !proof_cache with
  | None -> None
  | Some directory ->
      let key = Certificate.query_digest (Certificate.rewrite_rules_version ^ ":" ^ script) in
      Some (Filename.concat directory key)

let checked_query directory script =
  try
    Certificate.read (Filename.concat directory (Certificate.query_name 0 ".smt2")) = script
    && Certificate.read (Filename.concat directory "rewrites.rare") = Certificate.rewrites
    &&
    (Certificate.check ~directory 0;
     true)
  with Failure _ | Sys_error _ | Unix.Unix_error _ -> false

let captured_unsat () =
  match !capture with
  | None -> invalid_arg "SMT query capture is not active"
  | Some scripts -> Scripts.elements scripts

let solver_check script =
  let file = Temp.file "l-vc-" ".smt2" in
  Fun.protect
    ~finally:(fun () -> Sys.remove file)
    (fun () ->
      let output = open_out_bin file in
      Fun.protect ~finally:(fun () -> close_out output) (fun () -> output_string output script);
      try
        let status, text, errors =
          Certificate.execute ~timeout:3. ~poll:0.001
            ~on_timeout:(fun () -> (Unix.WSIGNALED Sys.sigkill, "", "timeout"))
            (executable ())
            [ "--lang=smt2"; "--tlimit=2000"; file ]
        in
        match (status, String.trim text) with
        | Unix.WEXITED 0, "unsat" -> Unsat
        | Unix.WEXITED 0, "sat" -> Sat
        | _ ->
            let words =
              String.lowercase_ascii (text ^ " " ^ errors)
              |> String.map (function 'a' .. 'z' as letter -> letter | _ -> ' ')
              |> String.split_on_char ' '
            in
            if List.mem "timeout" words then timeout () else Unknown (String.trim (text ^ errors))
      with Unix.Unix_error (error, _, _) -> Unknown (Unix.error_message error))

(* Cache only exact queries during one verification. Certificate replay
   always uses its checked set and bypasses this ordinary solver cache. *)
let cache = ref None

let with_cache action =
  let previous = !cache in
  cache := Some (Hashtbl.create 128);
  Fun.protect ~finally:(fun () -> cache := previous) action

let solve_query script =
  match cached_query script with
  | Some directory when checked_query directory script ->
      incr cache_hits;
      Unsat
  | path ->
      let result = solver_check script in
      (match (path, result) with
      | Some directory, Unsat when not (Sys.file_exists directory) -> (
          try ignore (Certificate.export ~directory `Null [ script ])
          with Failure _ | Sys_error _ | Unix.Unix_error _ -> ())
      | _ -> ());
      result

let solve script =
  match !cache with
  | None -> solve_query script
  | Some table -> (
      match Hashtbl.find_opt table script with
      | Some answer -> answer
      | None ->
          let answer = solve_query script in
          (match answer with Sat | Unsat -> Hashtbl.add table script answer | Unknown _ -> ());
          answer)

type request = { digest : string; purpose : string list; assumptions : int; discharged : bool }

let recorder = ref None
let purpose = ref []

let scoped cell value action =
  let saved = !cell in
  cell := value;
  Fun.protect ~finally:(fun () -> cell := saved) action

let with_purpose name action = scoped purpose (name :: !purpose) action

let trace action =
  let log = ref [] in
  let result = scoped purpose [] (fun () -> scoped recorder (Some log) action) in
  (result, List.rev !log)

let request_json r =
  `Assoc
    [
      ("query", `String r.digest);
      ("purpose", `List (List.map (fun s -> `String s) r.purpose));
      ("assumptions", `Int r.assumptions);
      ("discharged", `Bool r.discharged);
    ]

let check ?(usage = "direct query") ?(assumptions = 0) script =
  incr queries;
  !debug_script script;
  let answer =
    match !replay_queries with
    | Some scripts ->
        if Scripts.mem script scripts then Unsat
        else Unknown "query has no independently checked SMT certificate"
    | None -> solve script
  in
  Option.iter
    (fun log ->
      let request =
        {
          digest = Certificate.query_digest script;
          purpose = List.rev (usage :: !purpose);
          assumptions;
          discharged = answer = Unsat;
        }
      in
      log := request :: !log)
    !recorder;
  if answer = Unsat then
    Option.iter (fun scripts -> capture := Some (Scripts.add script scripts)) !capture;
  answer
