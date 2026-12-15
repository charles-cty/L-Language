open L_language

(* Shared scaffolding for the test executables.

   Every test program lives in its own executable, so the counters and the
   temporary-file prefix below are naturally scoped to one test file.  Test
   modules keep only their own cases and open this module for the rest. *)

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

(* The executable name names the test; failures and temporary files carry it. *)
let label = Filename.(remove_extension (basename Sys.argv.(0)))

let matches expected actual =
  match (expected, actual) with
  | Ok wanted, Ok actual -> wanted = actual
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

(* True when [action] is rejected with a diagnostic. *)
let rejects action =
  try
    ignore (action ());
    false
  with Diagnostic.Error _ -> true

let describe = function Ok value -> value | Error message -> message

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file (label ^ "-") suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

(* Runs [executable] with [arguments] and returns its exit status and its
   standard output and standard error, with surrounding whitespace removed. *)
let execute ?env executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let argv = Array.of_list (executable :: arguments) in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close stdout;
                Unix.close stderr)
              (fun () ->
                let pid =
                  match env with
                  | None -> Unix.create_process executable argv Unix.stdin stdout stderr
                  | Some env -> Unix.create_process_env executable argv env Unix.stdin stdout stderr
                in
                snd (Unix.waitpid [] pid))
          in
          (status, String.trim (read output), String.trim (read errors))))

(* Type checks and analyzes a source program; [file] only labels diagnostics. *)
let parse_and_check ?(file = label ^ ".l") source = Elaborate.parse_and_check ~file source

let interpreted ?(limits = Interpret.default_limits) ?(entry = "main") program =
  match Interpret.run ~limits program ~entry [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

(* Compiles [program] to C, builds it with the sanitizers enabled, and runs it.
   [address_space] and [stack], when given, bound the process resources in
   bytes through prlimit. *)
let native ?(limits = Interpret.default_limits) ?(sanitize = true) ?address_space ?stack
    ?(entry = "main") program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize ~limits program
        ~entry;
      let limit format bytes = Printf.sprintf format bytes bytes in
      let bounds =
        List.filter_map Fun.id
          [
            Option.map (limit "--as=%d:%d") address_space;
            Option.map (limit "--stack=%d:%d") stack;
          ]
      in
      let command, arguments =
        match bounds with
        | [] -> (executable, [])
        | flags -> ("prlimit", flags @ [ "--"; executable ])
      in
      match execute command arguments with
      | Unix.WEXITED 0, output, "" -> Ok (String.trim output)
      | Unix.WEXITED 2, "", errors -> Error (String.trim errors)
      | _, output, errors ->
          failwith (Printf.sprintf "%s: native execution: %s%s" label output errors))

(* The value of a run that must succeed. *)
let unwrap = function
  | Ok value -> value
  | Error message -> failwith (Printf.sprintf "%s: %s" label message)

(* Asserts that [run] produces [expected], where an expected [Error] is a
   prefix of the reported diagnostic. *)
let expect ?(label = label) run expected =
  let actual = run () in
  ensure (matches expected actual)
    (Printf.sprintf "%s: expected %s, got %s" label (describe expected) (describe actual))

let expected_native ?limits ?sanitize ?address_space ?stack ?entry ~expected program =
  expect
    (fun () -> native ?limits ?sanitize ?address_space ?stack ?entry program)
    expected

let expected_interpreted ?limits ?entry ~expected program =
  expect (fun () -> interpreted ?limits ?entry program) expected

(* Checks the program and discharges its proof obligations, reporting any goal
   that could not be established before admitting it for execution. *)
let proved program =
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (goal : Prove.evidence) ->
        if not (Prove.proved goal) then Printf.eprintf "%s: %s\n%!" goal.subject goal.goal)
      report.goals;
  ensure (Prove.success report) (label ^ ": proof");
  Prove.admit program
