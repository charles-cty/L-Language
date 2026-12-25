open L_language

let read path =
  let input = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in input)
    (fun () -> really_input_string input (in_channel_length input))

let with_file suffix action =
  let path = Temp.file "l-comparison-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let require condition message = if not condition then failwith message

type comparison = {
  name : string;
  target : string;
  variants : string list;
  expected_workload : string;
}

let stable_selection =
  {
    name = "stable selection";
    target = "select";
    variants = [ "benchmarks/stable-selection/loop.l"; "benchmarks/stable-selection/array.l" ];
    expected_workload = string_of_int (16 * ((17 * 7) + (37 * 19)));
  }

let forest_roots =
  {
    name = "forest roots";
    target = "forestRoots";
    variants = [ "benchmarks/forest-roots/jumps.l"; "benchmarks/forest-roots/traversal.l" ];
    expected_workload = string_of_int (29 * 3);
  }

let timed action =
  let before = Unix.gettimeofday () in
  let result = action () in
  (result, Unix.gettimeofday () -. before)

let command executable arguments =
  with_file ".stdout" (fun output ->
      with_file ".stderr" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
          and stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close stdout;
                Unix.close stderr)
              (fun () ->
                let pid =
                  Unix.create_process executable
                    (Array.of_list (executable :: arguments))
                    Unix.stdin stdout stderr
                in
                snd (Unix.waitpid [] pid))
          in
          require (status = Unix.WEXITED 0) ("command failed: " ^ executable ^ ": " ^ read errors);
          String.trim (read output)))

let first_line text = List.hd (String.split_on_char '\n' text)
let json_strings values = `List (List.map (fun value -> `String value) values)

let compiler_fingerprint () =
  let sources =
    Sys.readdir "lib" |> Array.to_list
    |> List.filter (fun name ->
           Filename.check_suffix name ".ml" || Filename.check_suffix name ".mli")
    |> List.map (Filename.concat "lib")
  in
  let sources = List.sort String.compare ("runtime/l_runtime.h" :: sources) in
  let files = List.map (fun path -> path ^ ":" ^ Digest.to_hex (Digest.file path)) sources in
  Digest.to_hex (Digest.string (String.concat "\n" files))

let rec expression_json (e : Syntax.expr) =
  let recurse = expression_json in
  match e.node with
  | Number n -> `List [ `String "number"; `String (Z.to_string n) ]
  | StringLiteral s -> `List [ `String "string"; `String s ]
  | Boolean b -> `Bool b
  | Name n -> `String n
  | Vector xs -> `List (`String "vector" :: List.map recurse xs)
  | Tuple xs -> `List (`String "tuple" :: List.map recurse xs)
  | TheoremApply _ -> invalid_arg "theorem application in benchmark signature"
  | Call (f, args) -> `List (`String "call" :: recurse f :: List.map recurse args)
  | Index (x, i) -> `List [ `String "index"; recurse x; recurse i ]
  | Unary (op, x) -> `List [ `String (Operator.name op); recurse x ]
  | Binary (op, a, b) -> `List [ `String (Operator.name op); recurse a; recurse b ]
  | If (c, a, b) -> `List [ `String "if"; recurse c; recurse a; recurse b ]
  | Old x -> `List [ `String "old"; recurse x ]
  | Projection (x, i) -> `List [ `String "projection"; recurse x; `Int i ]
  | Field (x, name) -> `List [ `String "field"; recurse x; `String name ]
  | RecordLiteral (name, members) ->
      `List
        [
          `String "record";
          `String name;
          `List (List.map (fun (n, x) -> `List [ `String n; recurse x ]) members);
        ]
  | Lambda (ps, body) ->
      `List
        [
          `String "lambda";
          `List
            (List.map
               (fun (n, t) -> `List [ `String n; Option.fold ~none:`Null ~some:type_json t ])
               ps);
          recurse body;
        ]
  | Quantify (q, n, d, p) -> `List [ `String (Operator.name q); `String n; recurse d; recurse p ]
  | Match (x, arms) ->
      `List
        [
          `String "match";
          recurse x;
          `List
            (List.map
               (fun (n, b, t) ->
                 `List
                   [ `String n; (match b with None -> `Null | Some n -> `String n); recurse t ])
               arms);
        ]
  | Block body -> `List [ `String "block"; block_json body ]
  | Perform _ | Handle _ ->
      Diagnostic.error e.span "effectful expressions cannot occur in module interfaces"

and block_json body =
  `List
    (List.map
       (fun (s : Syntax.stmt) ->
         match s.statement with
         | Let (false, name, annotation, value) ->
             `List
               [
                 `String "let";
                 `String name;
                 (match annotation with None -> `Null | Some t -> type_json t);
                 expression_json value;
               ]
         | Return value -> `List [ `String "return"; expression_json value ]
         | Branch (condition, yes, no) ->
             `List [ `String "if"; expression_json condition; block_json yes; block_json no ]
         | _ -> Diagnostic.error s.span "effectful statements cannot occur in module interfaces")
       body)

and type_json (ty : Syntax.typ) =
  match ty with
  | Borrowed (family, scalar) -> `List [ `String "borrowed"; `String family; type_json scalar ]
  | Named (name, ds) ->
      `List
        (`String ("named:" ^ name)
        :: List.map
             (function
               | Syntax.TypeArgument t -> type_json t | DimensionArgument e -> expression_json e)
             ds)
  | Scalar s ->
      `List
        [
          `String "scalar";
          `Int
            (match s with
            | Bool -> 0
            | Nat -> 1
            | I64 -> 2
            | Integer -> 3
            | Unit -> 4
            | String -> 5);
        ]
  | Bytes -> `List [ `String "bytes" ]
  | Array (s, ds) -> `List (type_json s :: List.map expression_json ds)
  | Product ts -> `List (`String "product" :: List.map type_json ts)
  | Result (a, b) -> `List [ `String "result"; type_json a; type_json b ]
  | Never -> `List [ `String "never" ]
  | Function (ps, r, _) -> `List [ `String "function"; `List (List.map type_json ps); type_json r ]
  | AffineFunction (ps, r, _) ->
      `List [ `String "affine-function"; `List (List.map type_json ps); type_json r ]
  | Ranked (callback, ranks) ->
      `List [ `String "ranked"; type_json callback; `List (List.map expression_json ranks) ]

let signature (fn : Syntax.function_decl) =
  `Assoc
    [
      ("type_parameters", json_strings fn.type_parameters);
      ("dimensions", json_strings fn.dimensions);
      ( "instances",
        `List (List.map (fun (name, typ) -> `List [ `String name; type_json typ ]) fn.instances) );
      ( "parameters",
        `List (List.map (fun (name, typ) -> `List [ `String name; type_json typ ]) fn.parameters) );
      ("result", `String fn.result);
      ("result_type", type_json fn.result_type);
      ("witness", match fn.witness with None -> `Null | Some name -> `String name);
      ("effects", json_strings fn.effects);
      ("requires", `List (List.map expression_json fn.requires));
      ("ensures", `List (List.map expression_json fn.ensures));
      ( "operation_contracts",
        `List
          (List.map
             (fun (instance, operation, name, condition) ->
               `List [ `String instance; `String operation; `String name; expression_json condition ])
             fn.operation_conditions) );
    ]

let rec annotations body =
  List.fold_left
    (fun (invariants, measures, claims) (statement : Syntax.stmt) ->
      let own, nested =
        match statement.statement with
        | Syntax.While (_, conditions, measure, body) ->
            ((List.length conditions, (if Option.is_some measure then 1 else 0), 0), [ body ])
        | Syntax.HaveProof _ | Syntax.Assert _ -> ((0, 0, 1), [])
        | Syntax.Branch (_, yes, no) -> ((0, 0, 0), [ yes; no ])
        | Syntax.Borrow (_, _, _, _, _, body)
        | Syntax.BufferView (_, _, body)
        | Syntax.MutView (_, _, body)
        | Syntax.Reference (_, _, _, body)
        | Syntax.Buffer (_, _, _, body)
        | Syntax.Region (_, _, body) ->
            ((0, 0, 0), [ body ])
        | _ -> ((0, 0, 0), [])
      in
      let a, b, c =
        List.fold_left
          (fun (a, b, c) body ->
            let x, y, z = annotations body in
            (a + x, b + y, c + z))
          own nested
      in
      (invariants + a, measures + b, claims + c))
    (0, 0, 0) body

let rec quantifiers = function
  | Prove.Op ((`Forall | `Exists), args) -> 1 + List.fold_left (fun n x -> n + quantifiers x) 0 args
  | Prove.Op (_, args) -> List.fold_left (fun n x -> n + quantifiers x) 0 args
  | _ -> 0

let measure_proof program =
  let before = Smt.query_count () in
  let report, seconds = timed (fun () -> Prove.run program) in
  require (Prove.success report) "benchmark specification remains unproved";
  (report, seconds, Smt.query_count () - before)

let median values =
  let values = List.sort Float.compare values in
  List.nth values (List.length values / 2)

let minimum_budget program =
  let succeeds elements =
    match
      Interpret.run ~limits:{ Interpret.default_limits with elements } program ~entry:"main" []
    with
    | Ok _ -> true
    | Error error when String.starts_with ~prefix:"ResourceExhausted" error.message -> false
    | Error error -> failwith error.message
  in
  let rec search low high =
    if low = high then low
    else
      let middle = low + ((high - low) / 2) in
      if succeeds middle then search low middle else search (middle + 1) high
  in
  search 0 Interpret.default_limits.elements

let evaluate ~comparison ~trials ~time_tool path =
  let source = read path in
  let syntax = L_language.Modules.load_source ~file:path source in
  let selected =
    List.find (fun (fn : Syntax.function_decl) -> fn.name = comparison.target) syntax.functions
  in
  let program, check_seconds = timed (fun () -> Elaborate.check syntax) in
  let report, prove_seconds, queries = measure_proof program in
  let record, record_seconds = timed (fun () -> Prove.json program report) in
  let before = Smt.query_count () in
  let replayed, replay_seconds = timed (fun () -> Prove.replay program record) in
  require replayed "benchmark proof replay failed";
  let replay_queries = Smt.query_count () - before in
  let unrelated =
    Syntax.parse ~file:"benchmarks/stable-selection/unrelated.l"
      (read "benchmarks/stable-selection/unrelated.l")
  in
  let changed =
    Elaborate.check { syntax with functions = syntax.functions @ unrelated.functions }
  in
  let changed_report, changed_seconds, changed_queries = measure_proof changed in
  require
    (List.length changed_report.goals = List.length report.goals)
    "unrelated function changed obligation count";
  require (not (Prove.replay changed record)) "changed source accepted old proof record";
  let admitted = Prove.admit program in
  let interpreted, interpret_seconds =
    timed (fun () ->
        List.init trials (fun _ ->
            match Interpret.run admitted ~entry:"main" [] with
            | Ok value -> Interpret.display value
            | Error error -> failwith error.message))
  in
  require
    (List.for_all (( = ) comparison.expected_workload) interpreted)
    "benchmark interpreter disagrees with model";
  let native =
    with_file "" (fun executable ->
        let _, build_seconds =
          timed (fun () ->
              Emit_c.build ~runtime:"runtime/l_runtime.h" ~output:executable admitted ~entry:"main")
        in
        let samples =
          List.init trials (fun _ ->
              with_file ".rss" (fun memory ->
                  let output, seconds =
                    timed (fun () -> command time_tool [ "-f"; "%M"; "-o"; memory; executable ])
                  in
                  require
                    (output = comparison.expected_workload)
                    "benchmark native result disagrees with model";
                  (seconds, int_of_string (String.trim (read memory)))))
        in
        `Assoc
          [
            ("build_seconds", `Float build_seconds);
            ("wall_seconds", `List (List.map (fun (seconds, _) -> `Float seconds) samples));
            ("median_wall_seconds", `Float (median (List.map fst samples)));
            ("peak_rss_kib", `Int (List.fold_left (fun peak (_, rss) -> max peak rss) 0 samples));
          ])
  in
  let goals =
    List.filter (fun (e : Prove.evidence) -> e.subject = comparison.target) report.goals
  in
  let without_smt =
    List.filter (fun (e : Prove.evidence) -> not (List.mem "cvc5" e.dependencies)) goals
  in
  let residual = List.filter (fun (e : Prove.evidence) -> not (Prove.proved e)) report.goals in
  let invariants, measures, claims = annotations selected.body in
  `Assoc
    [
      ("source", `String path);
      ("source_fingerprint", Yojson.Basic.Util.member "source_fingerprint" record);
      ("signature", signature selected);
      ("rules_version", Yojson.Basic.Util.member "rules_version" record);
      ("manual_invariants", `Int invariants);
      ("manual_loop_measures", `Int measures);
      ("manual_claims", `Int claims);
      ("manual_theorems", `Int (List.length syntax.theorems));
      ("solver_specific_annotations", `Int 0);
      ("target", `String comparison.target);
      ("target_obligations", `Int (List.length goals));
      ("target_goals_without_reported_smt_dependency", `Int (List.length without_smt));
      ("residual_obligations", `Int (List.length residual));
      ( "residual_quantifiers",
        `Int
          (List.fold_left (fun n (e : Prove.evidence) -> n + quantifiers e.proposition) 0 residual)
      );
      ("check_seconds", `Float check_seconds);
      ("prove_seconds", `Float prove_seconds);
      ("prove_smt_queries", `Int queries);
      ("record_admission_seconds", `Float record_seconds);
      ("replay_seconds", `Float replay_seconds);
      ("replay_smt_queries", `Int replay_queries);
      ("unused_function_prove_seconds", `Float changed_seconds);
      ("unused_function_smt_queries", `Int changed_queries);
      ("unused_function_same_obligations", `Bool true);
      ("unused_function_invalidates_record", `Bool true);
      ("interpreter_seconds_per_trial", `Float (interpret_seconds /. float_of_int trials));
      ("minimum_interpreter_element_budget", `Int (minimum_budget admitted));
      ("native", native);
    ]

let () =
  let trials = ref 5
  and output = ref "_build/stable-selection-comparison.json"
  and time_tool = ref "/usr/bin/time"
  and case = ref "stable-selection" in
  Arg.parse
    [
      ("--trials", Arg.Set_int trials, "Number of execution samples");
      ("--output", Arg.Set_string output, "Output JSON file");
      ("--time-tool", Arg.Set_string time_tool, "GNU time executable");
      ("--case", Arg.Set_string case, "stable-selection or forest-roots");
    ]
    (fun _ -> raise (Arg.Bad "unexpected positional argument"))
    "compare [options] (run from repository root)";
  require (!trials > 0) "trials must be positive";
  let comparison =
    match !case with
    | "stable-selection" -> stable_selection
    | "forest-roots" -> forest_roots
    | _ -> failwith "unknown comparison case"
  in
  let interfaces =
    List.map
      (fun path ->
        let syntax = L_language.Modules.load ~file:path in
        let target =
          List.find
            (fun (fn : Syntax.function_decl) -> fn.name = comparison.target)
            syntax.functions
        in
        signature target)
      comparison.variants
  in
  require (List.for_all (( = ) (List.hd interfaces)) interfaces) "benchmark signatures differ";
  let variants =
    List.map (evaluate ~comparison ~trials:!trials ~time_tool:!time_tool) comparison.variants
  in
  let signatures = List.map (Yojson.Basic.Util.member "signature") variants in
  require (List.for_all (( = ) (List.hd signatures)) signatures) "benchmark signatures differ";
  let report =
    `Assoc
      [
        ("schema_version", `Int 2);
        ("case", `String comparison.name);
        ("trials", `Int !trials);
        ("same_signature_and_contract", `Bool true);
        ("compiler_source_fingerprint", `String (compiler_fingerprint ()));
        ("certificate_checked", `Bool false);
        ("native_sanitized", `Bool false);
        ("runtime_guards_retained", `Bool true);
        ("execution_steps_limit", `Int Interpret.default_limits.steps);
        ("execution_elements_limit", `Int Interpret.default_limits.elements);
        ("expected_workload_result", `String comparison.expected_workload);
        ("ocaml_version", `String Sys.ocaml_version);
        ("platform", `String (command "uname" [ "-srm" ]));
        ("cvc5_version", `String (first_line (command (Smt.executable ()) [ "--version" ])));
        ( "c_compiler",
          `String
            (first_line
               (command (Option.value (Sys.getenv_opt "CC") ~default:"cc") [ "--version" ])) );
        ("variants", `List variants);
      ]
  in
  let channel = open_out_bin !output in
  Fun.protect
    ~finally:(fun () -> close_out channel)
    (fun () ->
      output_string channel (Yojson.Basic.pretty_to_string report);
      output_char channel '\n');
  Printf.printf "Wrote equal-contract comparison to %s\n" !output
