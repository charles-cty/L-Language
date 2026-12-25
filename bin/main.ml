open L_language

let write path text =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () -> output_string ch text)

let usage ?(status = 64) () =
  print_endline
    "Usage: lc (check|prove|audit|replay|run|build|dump-core|dump-facts|analyze) FILE [options]";
  print_endline "       lc interface FILE --module NAME --signature SIG -o FILE.lmi";
  print_endline "       lc compile FILE [--use NAME=FILE.lmi]... -o FILE.lmo";
  print_endline "       lc link FILE.lmo ... -o PATH";
  print_endline "Options: --entry NAME --arg EXPR --steps N --elements N --json FILE";
  print_endline "         --profile debug|release|performance|native (build)";
  print_endline "         -o PATH --development --sanitize --runtime HEADER --rules FILE";
  print_endline "         --certificates DIRECTORY (prove or replay)";
  print_endline "         --proof-cache DIRECTORY (prove; recheck cached SMT proofs)";
  print_endline "         --verbose | --debug (prove)";
  print_endline "         --reachable-only (run, build, prove or replay)";
  print_endline "run and build require all proof obligations by default.";
  print_endline "--development warns about deferred goals and keeps all runtime guards.";
  print_endline "--reachable-only limits proof goals to the entry and its callees.";
  exit status

let resource name fallback =
  let prefix = Filename.dirname (Filename.dirname (Unix.realpath Sys.executable_name)) in
  let installed = Filename.concat (Filename.concat prefix "share/l_language") name in
  if Sys.file_exists installed then installed
  else
    let built = Filename.concat prefix fallback in
    if Sys.file_exists built then built else fallback

let () =
  try
    if
      (Array.length Sys.argv = 2 || Array.length Sys.argv = 3)
      && List.mem Sys.argv.(Array.length Sys.argv - 1) [ "--help"; "-h" ]
    then usage ~status:0 ();
    if Array.length Sys.argv < 3 then usage ();
    let command = Sys.argv.(1) and file = Sys.argv.(2) in
    let entry = ref "main" and output = ref "a.out" and development = ref false in
    let runtime = ref (resource "l_runtime.h" "runtime/l_runtime.h")
    and rules = ref (resource "analysis.dl" "analysis/analysis.dl") in
    let verbose = ref false and debug = ref false and reachable_only = ref false in
    let steps = ref Interpret.default_limits.steps
    and elements = ref Interpret.default_limits.elements in
    let json = ref None and arguments = ref [] and sanitize = ref false in
    let profile = ref None in
    let certificates = ref None in
    let proof_cache = ref None in
    let owner = ref "" and signature = ref "" and uses = ref [] and objects = ref [ file ] in
    let index = ref 3 in
    let parameter () =
      incr index;
      if !index >= Array.length Sys.argv then usage ();
      Sys.argv.(!index)
    in
    let integer_parameter () =
      match int_of_string_opt (parameter ()) with Some value -> value | None -> usage ()
    in
    while !index < Array.length Sys.argv do
      (match Sys.argv.(!index) with
      | "--module" -> owner := parameter ()
      | "--signature" -> signature := parameter ()
      | "--use" -> uses := parameter () :: !uses
      | path when command = "link" && not (String.starts_with ~prefix:"-" path) ->
          objects := path :: !objects
      | "--entry" -> entry := parameter ()
      | "-o" -> output := parameter ()
      | "--development" -> development := true
      | "--verbose" -> verbose := true
      | "--debug" ->
          debug := true;
          verbose := true
      | "--reachable-only" -> reachable_only := true
      | "--profile" when command="build" ->
          profile := Some (match parameter () with
            | "debug" -> `Debug | "release" -> `Release
            | "performance" -> `Performance | "native" -> `Native | _ -> usage ())
      | "--sanitize" -> sanitize := true
      | "--runtime" -> runtime := parameter ()
      | "--rules" -> rules := parameter ()
      | "--steps" -> steps := integer_parameter ()
      | "--elements" -> elements := integer_parameter ()
      | "--json" -> json := Some (parameter ())
      | "--certificates" -> certificates := Some (parameter ())
      | "--proof-cache" -> proof_cache := Some (parameter ())
      | "--arg" -> arguments := !arguments @ [ parameter () ]
      | _ -> usage ());
      incr index
    done;
    if !verbose && command <> "prove" then failwith "--verbose and --debug require prove";
    if !debug then Proof_output.debug_queries ();
    if !reachable_only && not (List.mem command [ "run"; "build"; "prove"; "replay" ]) then
      failwith "--reachable-only requires run, build, prove or replay";
    if Option.is_some !certificates && command <> "prove" && command <> "replay" then
      failwith "--certificates requires prove or replay";
    Option.iter (fun _ -> Smt.begin_capture ()) !certificates;
    Option.iter
      (fun directory ->
        if command <> "prove" then failwith "--proof-cache requires prove";
        Smt.use_proof_cache ~directory)
      !proof_cache;
    if command = "replay" then
      Option.iter (fun directory -> Smt.use_certificates ~directory) !certificates;
    if !steps < 1 || !elements < 0 then
      failwith "budgets must be nonnegative; steps must be positive";
    let bindings, imports = Artifact.bindings !uses in
    if command = "interface" then (
      if !owner = "" || !signature = "" || !output = "a.out" then usage ();
      Artifact.publish ~bindings ~imports ~file ~owner:!owner ~signature:!signature ~output:!output;
      exit 0);
    if command = "link" then (
      Artifact.link ~runtime:!runtime ~output:!output (List.rev !objects);
      exit 0);
    if
      command = "compile"
      && (!development || !sanitize || !arguments <> [] || !entry <> "main" || !output = "a.out")
    then failwith "compile needs -o FILE and full verification with the default entry";
    let source = Modules.read file in
    let syntax =
      Modules.load_source ~bindings ~imports ~separate:(command = "compile") ~file source
    in
    let limits = { Interpret.steps = !steps; elements = !elements } in
    let plan =
      if command = "compile" then
        Some
          (Artifact.plan ~runtime:!runtime ~output:!output ~file ~source ~bindings ~limits syntax)
      else None
    in
    if syntax.assumptions <> [] then
      Printf.printf "conditional on: %s\n" (String.concat ", " (List.map fst syntax.assumptions));
    if command = "run" || command = "build" || !reachable_only then
      entry := Modules.entry syntax !entry;
    let requested_entry = !entry in
    if command = "run" || command = "build" then
      List.iter
        (fun (fn : Syntax.function_decl) ->
          if fn.name = !entry then (
            if fn.instances <> [] then
              Diagnostic.error fn.span "entry effect instances must be supplied by an L handler";
            if
              List.exists
                (fun (_, typ) -> match typ with Syntax.Borrowed _ -> true | _ -> false)
                fn.parameters
            then Diagnostic.error fn.span "entry borrowed resources must be supplied by an L owner"))
        syntax.functions;
    let syntax =
      if !arguments = [] then syntax
      else
        let fn =
          match List.find_opt (fun f -> f.Syntax.name = !entry) syntax.functions with
          | Some fn -> fn
          | None -> failwith "entry function not found"
        in
        let arguments =
          List.map
            (fun text ->
              let parser =
                { Syntax.tokens = Syntax.Lexer.scan ~file:"<argument>" text; position = 0 }
              in
              let argument = Syntax.expression parser 0 in
              Syntax.expect parser "<eof>";
              Modules.argument syntax argument)
            !arguments
        in
        let rec fresh_entry index =
          let name = "cli_entry_" ^ string_of_int index in
          if
            List.exists (fun f -> f.Syntax.name = name) syntax.functions
            || List.exists (fun (r : Syntax.record_decl) -> r.record_name = name) syntax.records
            || List.exists
                 (fun (d : Syntax.sum_decl) -> d.sum_name = name || List.mem_assoc name d.variants)
                 syntax.sums
          then fresh_entry (index + 1)
          else name
        in
        let entry_name = fresh_entry 0 in
        let call =
          Syntax.expr fn.span (Syntax.Call (Syntax.expr fn.span (Syntax.Name !entry), arguments))
        in
        let probe =
          {
            fn with
            Syntax.name = entry_name;
            type_parameters = [];
            instances = [];
            dimensions = [];
            parameters = [];
            result = "cli_result";
            result_type = Syntax.Scalar Syntax.Unit;
            witness = None;
            requires = [];
            ensures = [];
            operation_conditions = [];
            effects = List.sort_uniq compare (fn.effects @ Syntax.unspecified_row.labels);
            body = [ { Syntax.statement = Syntax.Eval call; span = fn.span } ];
          }
        in
        let checked_probe =
          Elaborate.check { syntax with functions = syntax.functions @ [ probe ] }
        in
        let probe =
          List.find (fun f -> f.Core.source.name = entry_name) (Core.functions checked_probe)
        in
        let inferred =
          match probe.body with
          | [ { operation = Core.Eval term; _ } ] -> term.typ
          | _ -> assert false
        in
        let result_type, witness =
          match inferred with
          | Core.Array (s, dimensions)
            when List.for_all (function Core.Known _ -> true | _ -> false) dimensions ->
              ( Syntax.Array
                  ( Core.source_type fn.span s,
                    List.map
                      (function
                        | Core.Known n -> Syntax.expr fn.span (Syntax.Number n) | _ -> assert false)
                      dimensions ),
                None )
          | Core.Array (s, [ _ ]) ->
              ( Syntax.Array
                  (Core.source_type fn.span s, [ Syntax.expr fn.span (Syntax.Name "cli_size") ]),
                Some "cli_size" )
          | Core.Array _ ->
              Diagnostic.error fn.span "CLI result needs concrete multidimensional shape witnesses"
          | _ -> (Core.source_type fn.span inferred, None)
        in
        let adapter =
          {
            fn with
            Syntax.name = entry_name;
            type_parameters = [];
            instances = [];
            dimensions = [];
            parameters = [];
            result = "cli_result";
            result_type;
            witness;
            requires = [];
            ensures = [];
            operation_conditions = [];
            effects = List.sort_uniq compare (fn.effects @ Syntax.unspecified_row.labels);
            effect_tail = None;
            bounds = [];
            provider = None;
            row_parameters = [];
            effects_explicit = true;
            body = [ { Syntax.statement = Syntax.Return call; span = fn.span } ];
          }
        in
        entry := entry_name;
        { syntax with functions = syntax.functions @ [ adapter ] }
    in
    let p = Elaborate.check syntax in
    if command = "audit" then (
      let entries = Audit.run p in
      List.iter
        (fun (entry : Audit.entry) ->
          Printf.printf "%s:%d: %s: %s: %s\n" entry.span.file entry.span.line entry.subject
            (Audit.status_name entry.status) entry.reason)
        entries;
      Option.iter
        (fun path -> write path (Yojson.Basic.pretty_to_string (Audit.json p entries) ^ "\n"))
        !json;
      exit (if Audit.success entries then 0 else 1));
    let emit_json data =
      Option.iter (fun path -> write path (Yojson.Basic.pretty_to_string data ^ "\n")) !json
    in
    let on_reject diagnostic =
      Printf.eprintf "error[%s]: %s\n%!" diagnostic.Diagnostic.code
        (Diagnostic.outcome_name diagnostic.outcome);
      emit_json
        (`Assoc
          [ ("status", `String "rejected"); ("diagnostics", `List [ Diagnostic.json diagnostic ]) ])
    in
    let verify =
      match command with
      | "prove" | "check" | "compile" | "replay" -> Prove.Admission.verify_open
      | "run" | "build" -> Prove.Admission.check ~development:!development
      | _ -> Prove.Admission.check ~development:false
    in
    let admitted, full_report = verify ~on_reject p in
    let scope = if !reachable_only then Some requested_entry else None in
    let report =
      lazy
        (match scope with
        | None -> Lazy.force full_report
        | Some _ -> Proof_output.scoped p !entry (Lazy.force full_report))
    in
    let recorded () = Proof_output.json scope admitted (Lazy.force report) in
    let save_report () = if Option.is_some !json then emit_json (recorded ()) in
    if (command = "run" || command = "build") && not (Prove.success (Lazy.force report)) then (
      Proof_output.failures ~development:!development p (Lazy.force report);
      if not !development then (
        save_report ();
        failwith
          "proof obligations remain; use --development to retain guards and run with unproved goals"));
    (match command with
    | "compile" ->
        if not (Prove.success (Lazy.force report)) then (
          save_report ();
          Proof_output.failures ~development:false p (Lazy.force report);
          failwith "unproved module guarantees");
        Artifact.compile ~runtime:!runtime ~output:!output ~limits (Option.get plan) admitted
    | "check" ->
        Printf.printf "checked: %d functions; %d runtime guard sites retained\n"
          (List.length (Core.functions p))
          (List.length (Core.guards p))
    | "prove" ->
        let report = Lazy.force report in
        let subject name =
          if (not !debug) && !arguments <> [] && name = !entry then "entry " ^ requested_entry
          else name
        in
        Proof_output.print ~subject ~verbose:!verbose ~debug:!debug report;
        Option.iter
          (fun _ -> Printf.printf "%d cached SMT proofs rechecked\n" (Smt.proof_cache_hits ()))
          !proof_cache;
        save_report ();
        if not (Prove.success report) then (
          Proof_output.failures ~development:false p report;
          exit 1);
        Option.iter
          (fun directory ->
            let recorded = recorded () in
            let count = Certificate.export ~directory recorded (Smt.captured_unsat ()) in
            Printf.printf "%d distinct unsat SMT certificates checked; L rules remain trusted\n"
              count)
          !certificates
    | "replay" -> (
        match !certificates with
        | None ->
            if
              not (Prove.success (Lazy.force report) && recorded () = Yojson.Basic.from_file !output)
            then failwith "proof report does not replay for this source and rule version";
            print_endline "proof report replayed (trusted backend; no independent certificate)"
        | Some directory ->
            let report = Lazy.force report in
            if not (Prove.success report) then failwith "source proof remains unresolved";
            let recorded = recorded () in
            let count = Certificate.validate ~directory recorded (Smt.captured_unsat ()) in
            Printf.printf "%d distinct unsat SMT certificates rechecked; L rules remain trusted\n"
              count)
    | "run" -> (
        match Interpret.run ~limits admitted ~entry:!entry [] with
        | Ok value -> print_endline (Interpret.display value)
        | Error f ->
            prerr_endline (Diagnostic.render (f.at, f.message));
            exit 2)
    | "build" ->
        Emit_c.build ?profile:!profile ~reachable_only:!reachable_only ~runtime:!runtime ~output:!output
          ~sanitize:!sanitize ~limits admitted ~entry:!entry
    | "dump-core" ->
        let normalized = Prove.Admission.normalized admitted in
        let term_string term = Format.asprintf "%a" Cbpv.format term in
        let rec block depth body =
          List.iter
            (fun (s : Cbpv.statement) ->
              let prefix = String.make depth ' ' in
              match s.operation with
              | Bind (b, x) ->
                  Printf.printf "%s%s#%d : %s = %s\n" prefix b.name b.uid (Core.type_name b.typ)
                    (term_string x)
              | Unpack (w, b, x) ->
                  Printf.printf "%sunpack %s#%d,%s#%d = %s\n" prefix w.name w.uid b.name b.uid
                    (term_string x)
              | Set (b, x) -> Printf.printf "%s%s#%d := %s\n" prefix b.name b.uid (term_string x)
              | Return x -> Printf.printf "%sreturn %s\n" prefix (term_string x)
              | Assert x -> Printf.printf "%sassert %s\n" prefix (term_string x)
              | Have (x, reference, _) ->
                  Printf.printf "%shave %s by %s\n" prefix (term_string x) reference.lemma
              | HaveBlock (x, _) -> Printf.printf "%shave %s proof ... end\n" prefix (term_string x)
              | Loop (c, _, _, body) ->
                  Printf.printf "%swhile %s\n" prefix (term_string c);
                  block (depth + 2) body
              | Branch (c, a, b) ->
                  Printf.printf "%sif %s\n" prefix (term_string c);
                  block (depth + 2) a;
                  block (depth + 2) b
              | Lend (b, Storage.Split (cut, _, _), body) ->
                  Printf.printf "%sborrow splitMut(%s,%s)\n" prefix b.name (term_string cut);
                  block (depth + 2) body
              | Lend (parent, Storage.Whole view, body) ->
                  Printf.printf "%sborrow bufferView(%s) as %s\n" prefix parent.name view.name;
                  block (depth + 2) body
              | Lend (parent, Storage.Focus (path, view), body) ->
                  Printf.printf "%sborrow %s (%s) as %s\n" prefix parent.name (term_string path)
                    view.name;
                  block (depth + 2) body
              | Region (region, None, body) ->
                  Printf.printf "%sregion %s#%d\n" prefix region.name region.uid;
                  block (depth + 2) body
              | Region (buffer, Some capacity, body) ->
                  Printf.printf "%sbuffer %s#%d capacity %s\n" prefix buffer.name buffer.uid
                    (term_string capacity);
                  block (depth + 2) body
              | Eval x -> Printf.printf "%s%s\n" prefix (term_string x))
            body
        in
        List.iter
          (fun fn ->
            Printf.printf "fun %s\n" fn.Cbpv.source.name;
            block 2 fn.body)
          (Cbpv.functions normalized)
    | "dump-facts" -> Facts.write !output p
    | "analyze" -> Facts.run ~rules:!rules ~directory:!output p
    | _ -> usage ());
    if command <> "prove" then save_report ()
  with
  | Diagnostic.Error (at, message) ->
      prerr_endline (Diagnostic.render (at, message));
      exit 1
  | Yojson.Json_error message
  | Yojson.Basic.Util.Type_error (message, _)
  | Sys_error message
  | Failure message
  | Invalid_argument message ->
      prerr_endline message;
      exit 1
  | Unix.Unix_error (error, operation, path) ->
      Printf.eprintf "%s %s: %s\n" operation path (Unix.error_message error);
      exit 1
