open L_language

let write path text =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () -> output_string ch text)

let usage () =
  print_endline
    "Usage: lc (check|prove|audit|replay|run|build|dump-core|dump-facts|analyze) FILE [options]";
  print_endline "Options: --entry NAME --arg EXPR --steps N --elements N --json FILE";
  print_endline "         -o PATH --development --sanitize --runtime HEADER --rules FILE";
  print_endline "         --certificates DIRECTORY (prove or replay)";
  exit 64

let () =
  try
    if Array.length Sys.argv < 3 then usage ();
    let command = Sys.argv.(1) and file = Sys.argv.(2) in
    let entry = ref "main" and output = ref "a.out" and development = ref false in
    let runtime = ref "runtime/l_runtime.h" and rules = ref "analysis/analysis.dl" in
    let steps = ref Interpret.default_limits.steps
    and elements = ref Interpret.default_limits.elements in
    let json = ref None and arguments = ref [] and sanitize = ref false in
    let certificates = ref None in
    let index = ref 3 in
    let parameter () =
      incr index;
      if !index >= Array.length Sys.argv then usage ();
      Sys.argv.(!index)
    in
    while !index < Array.length Sys.argv do
      (match Sys.argv.(!index) with
      | "--entry" -> entry := parameter ()
      | "-o" -> output := parameter ()
      | "--development" -> development := true
      | "--sanitize" -> sanitize := true
      | "--runtime" -> runtime := parameter ()
      | "--rules" -> rules := parameter ()
      | "--steps" -> steps := int_of_string (parameter ())
      | "--elements" -> elements := int_of_string (parameter ())
      | "--json" -> json := Some (parameter ())
      | "--certificates" -> certificates := Some (parameter ())
      | "--arg" -> arguments := !arguments @ [ parameter () ]
      | _ -> usage ());
      incr index
    done;
    if Option.is_some !certificates && command <> "prove" && command <> "replay" then
      failwith "--certificates requires prove or replay";
    Option.iter (fun _ -> Smt.begin_capture ()) !certificates;
    if command = "replay" then
      Option.iter (fun directory -> Smt.use_certificates ~directory) !certificates;
    if !steps < 1 || !elements < 0 then
      failwith "budgets must be nonnegative; steps must be positive";
    let syntax = Modules.load ~file in
    if command = "run" || command = "build" then entry := Modules.entry syntax !entry;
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
            failures = [];
            total = false;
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
            failures = [];
            total = false;
            effects = fn.effects;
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
    let admitted, report = Prove.Admission.check p in
    let limits = { Interpret.steps = !steps; elements = !elements } in
    let save_report () =
      Option.iter
        (fun path ->
          write path
            (Yojson.Basic.pretty_to_string (Prove.admitted_json admitted (Lazy.force report)) ^ "\n"))
        !json
    in
    if
      (command = "run" || command = "build")
      && (not !development)
      && not (Prove.success (Lazy.force report))
    then (
      save_report ();
      failwith
        "functional proofs remain; use --development to retain guards and run with unproved goals");
    (match command with
    | "check" ->
        Printf.printf "checked: %d functions; %d runtime guard sites retained\n"
          (List.length (Core.functions p))
          (List.length (Core.guards p))
    | "prove" ->
        let report = Lazy.force report in
        List.iter
          (fun goal ->
            Printf.printf "%s: %s: %s (%s)\n" goal.Prove.subject (Prove.status_name goal) goal.goal
              (Prove.rule_name goal))
          report.goals;
        save_report ();
        if not (Prove.success report) then exit 1;
        Option.iter
          (fun directory ->
            let recorded = Prove.admitted_json admitted report in
            let count = Certificate.export ~directory recorded (Smt.captured_unsat ()) in
            Printf.printf "%d distinct unsat SMT certificates checked; L rules remain trusted\n"
              count)
          !certificates
    | "replay" -> (
        match !certificates with
        | None ->
            if not (Prove.replay p (Yojson.Basic.from_file !output)) then
              failwith "proof report does not replay for this source and rule version";
            print_endline "proof report replayed (trusted backend; no independent certificate)"
        | Some directory ->
            let report = Lazy.force report in
            if not (Prove.success report) then failwith "source proof remains unresolved";
            let recorded = Prove.admitted_json admitted report in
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
        Emit_c.build ~runtime:!runtime ~output:!output ~sanitize:!sanitize ~limits admitted
          ~entry:!entry
    | "dump-core" ->
        let normalized = Cbpv.normalize p in
        let term_string term = Format.asprintf "%a" Cbpv.format (Cbpv.find normalized term) in
        let rec block depth body =
          List.iter
            (fun (s : Core.statement) ->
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
                  Printf.printf "%shave %s by %s\n" prefix (Core.term_string x) reference.lemma
              | HaveBlock (x, _) ->
                  Printf.printf "%shave %s proof ... end\n" prefix (Core.term_string x)
              | Loop (c, _, _, body) ->
                  Printf.printf "%swhile %s\n" prefix (term_string c);
                  block (depth + 2) body
              | Branch (c, a, b) ->
                  Printf.printf "%sif %s\n" prefix (term_string c);
                  block (depth + 2) a;
                  block (depth + 2) b
              | Borrow (b, cut, _, _, body) ->
                  Printf.printf "%sborrow splitMut(%s,%s)\n" prefix b.name (term_string cut);
                  block (depth + 2) body
              | BufferView (parent, view, body) ->
                  Printf.printf "%sborrow bufferView(%s) as %s\n" prefix parent.name view.name;
                  block (depth + 2) body
              | Region (region, body) ->
                  Printf.printf "%sregion %s#%d\n" prefix region.name region.uid;
                  block (depth + 2) body
              | BufferScope (buffer, capacity, body) ->
                  Printf.printf "%sbuffer %s#%d capacity %s\n" prefix buffer.name buffer.uid
                    (term_string capacity);
                  block (depth + 2) body
              | Eval x -> Printf.printf "%s%s\n" prefix (term_string x))
            body
        in
        List.iter
          (fun fn ->
            Printf.printf "fn %s\n" fn.Core.source.name;
            block 2 fn.body)
          (Core.functions p)
    | "dump-facts" -> Facts.write !output p
    | "analyze" -> Facts.run ~rules:!rules ~directory:!output p
    | _ -> usage ());
    if command <> "prove" then save_report ()
  with
  | Diagnostic.Error (at, message) ->
      prerr_endline (Diagnostic.render (at, message));
      exit 1
  | Sys_error message | Failure message | Invalid_argument message ->
      prerr_endline message;
      exit 1
  | Unix.Unix_error (error, operation, path) ->
      Printf.eprintf "%s %s: %s\n" operation path (Unix.error_message error);
      exit 1
