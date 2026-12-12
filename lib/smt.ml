type result = Unsat | Sat | Unknown of string

let queries = ref 0
let query_count () = !queries
let executable = Certificate.solver

module Scripts = Set.Make (String)

let capture = ref None
let replay_queries = ref None
let begin_capture () = capture := Some Scripts.empty
let end_capture () = capture := None

let use_certificates ~directory =
  replay_queries := Some (Scripts.of_list (Certificate.load ~directory))

let use_solver () = replay_queries := None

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
      let argv = [| executable (); "--lang=smt2"; "--tlimit=2000"; file |] in
      try
        let channel = Unix.open_process_args_in argv.(0) argv in
        let lines = ref [] in
        (try
           while true do
             lines := input_line channel :: !lines
           done
         with End_of_file -> ());
        let status = Unix.close_process_in channel in
        let text = String.concat "\n" (List.rev !lines) in
        match (status, String.trim text) with
        | Unix.WEXITED 0, "unsat" -> Unsat
        | Unix.WEXITED 0, "sat" -> Sat
        | _ -> Unknown text
      with Unix.Unix_error (error, _, _) -> Unknown (Unix.error_message error))

(* Cache only exact queries during one verification. Certificate replay
   always uses its checked set and bypasses this ordinary solver cache. *)
let cache = ref None

let with_cache action =
  let previous = !cache in
  cache := Some (Hashtbl.create 128);
  Fun.protect ~finally:(fun () -> cache := previous) action

let solve script =
  match !cache with
  | None -> solver_check script
  | Some table -> (
      match Hashtbl.find_opt table script with
      | Some answer -> answer
      | None ->
          let answer = solver_check script in
          (match answer with Sat | Unsat -> Hashtbl.add table script answer | Unknown _ -> ());
          answer)

let check script =
  incr queries;
  let answer =
    match !replay_queries with
    | Some scripts ->
        if Scripts.mem script scripts then Unsat
        else Unknown "query has no independently checked SMT certificate"
    | None -> solve script
  in
  if answer = Unsat then
    Option.iter (fun scripts -> capture := Some (Scripts.add script scripts)) !capture;
  answer
