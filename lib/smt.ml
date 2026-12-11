type result = Unsat | Sat | Unknown of string

let queries = ref 0
let query_count () = !queries
let executable () = Option.value (Sys.getenv_opt "L_CVC5") ~default:"cvc5"

module Scripts = Set.Make (String)

let capture = ref None
let replay_queries = ref None
let begin_capture () = capture := Some Scripts.empty
let end_capture () = capture := None
let use_certificates scripts = replay_queries := Some (Scripts.of_list scripts)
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

let check script =
  incr queries;
  let answer =
    match !replay_queries with
    | Some scripts ->
        if Scripts.mem script scripts then Unsat
        else Unknown "query has no independently checked SMT certificate"
    | None -> solver_check script
  in
  if answer = Unsat then
    Option.iter (fun scripts -> capture := Some (Scripts.add script scripts)) !capture;
  answer
