open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read path =
  let input = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in input)
    (fun () -> really_input_string input (in_channel_length input))

let write path contents =
  let output = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out output) (fun () -> output_string output contents)

let with_file suffix action =
  let path = Temp.file "l-csv-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

exception Parse_error of string * int

(* The model recursively parses complete fields. It does not use scanner states
   or the production table representation. *)
let model input =
  let n = Array.length input in
  let get i =
    let byte = input.(i) in
    if byte > 255 then raise (Parse_error ("InvalidByte", i));
    byte
  in
  let field start =
    let value = Buffer.create 16 in
    let rec quoted i =
      if i = n then raise (Parse_error ("UnclosedQuote", start));
      let byte = get i in
      if byte = 34 then
        if i + 1 < n && get (i + 1) = 34 then (
          Buffer.add_char value '"';
          quoted (i + 2))
        else (Buffer.contents value, i + 1)
      else (
        Buffer.add_char value (Char.chr byte);
        quoted (i + 1))
    and plain i =
      if i = n then (Buffer.contents value, i)
      else
        let byte = get i in
        if byte = 44 || byte = 10 || byte = 13 then (Buffer.contents value, i)
        else if byte = 34 then raise (Parse_error ("UnexpectedQuote", i))
        else (
          Buffer.add_char value (Char.chr byte);
          plain (i + 1))
    in
    if start < n && get start = 34 then quoted (start + 1) else plain start
  in
  let rec row position cells =
    let value, next = field position in
    let cells = value :: cells in
    if next = n then (List.rev cells, next)
    else
      match get next with
      | 44 -> row (next + 1) cells
      | 10 -> (List.rev cells, next + 1)
      | 13 ->
          if next + 1 < n && input.(next + 1) = 10 then (List.rev cells, next + 2)
          else raise (Parse_error ("BareCarriageReturn", next))
      | _ -> raise (Parse_error ("MissingSeparator", next))
  in
  let rec rows position result =
    if position = n then List.rev result
    else
      let cells, next = row position [] in
      rows next (cells :: result)
  in
  try Ok (rows 0 []) with Parse_error (kind, at) -> Error (kind, at)

let nat n = Interpret.Num (Syntax.Nat, Z.of_int n)
let numbers xs = Interpret.Vector (Array.of_list (List.map nat xs))
let bytes text = List.init (String.length text) (fun i -> Char.code text.[i])
let text input = String.init (Array.length input) (fun i -> Char.chr input.(i))

let layout rows =
  let contents = Buffer.create 32 and ends = ref [] and row_ends = ref [] and fields = ref 0 in
  List.iter
    (fun row ->
      List.iter
        (fun field ->
          Buffer.add_string contents field;
          ends := Buffer.length contents :: !ends;
          incr fields)
        row;
      row_ends := !fields :: !row_ends)
    rows;
  Interpret.Tuple
    [
      numbers (bytes (Buffer.contents contents));
      numbers (List.rev !ends);
      numbers (List.rev !row_ends);
    ]

let expected = function
  | Ok rows -> Interpret.ResultValue (true, layout rows)
  | Error (kind, at) ->
      Interpret.ResultValue
        (false, Interpret.VariantValue ("Csv::Error", "Csv::" ^ kind, Some (nat at)))

let chunks rows =
  List.concat_map
    (fun row ->
      let fields =
        List.mapi
          (fun index value ->
            (if index = 0 then [] else [ "," ])
            @ [ "\"" ]
            @ List.init (String.length value) (fun i ->
                  if value.[i] = '"' then "\"\"" else String.make 1 value.[i])
            @ [ "\"" ])
          row
      in
      List.concat fields @ [ "\r\n" ])
    rows

let encoded rows = String.concat "" (chunks rows)

let encode_model rows limit =
  let rec append used = function
    | [] -> Interpret.ResultValue (true, numbers (bytes (encoded rows)))
    | chunk :: rest ->
        let required = used + String.length chunk in
        if required > limit then Interpret.ResultValue (false, nat required)
        else append required rest
  in
  append 0 (chunks rows)

let execute executable =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
          and stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close stdout;
                Unix.close stderr)
              (fun () ->
                let pid =
                  Unix.create_process "prlimit"
                    [| "prlimit"; "--nofile=32:32"; "--"; executable |]
                    Unix.stdin stdout stderr
                in
                snd (Unix.waitpid [] pid))
          in
          match (status, String.trim (read output), String.trim (read errors)) with
          | Unix.WEXITED 0, value, "" -> Ok value
          | Unix.WEXITED 2, "", error -> Error error
          | _, value, error -> failwith ("CSV native: " ^ value ^ error)))

let run ?(limits = Interpret.default_limits) program entry arguments =
  match Interpret.run ~limits program ~entry arguments with
  | Ok value -> value
  | Error error -> failwith error.message

let adapter syntax name target arguments =
  let fn =
    List.find (fun (fn : Syntax.function_decl) -> fn.name = target) syntax.Syntax.functions
  in
  let expression node = Syntax.expr fn.span node in
  let call = expression (Syntax.Call (expression (Syntax.Name target), arguments)) in
  {
    fn with
    name;
    type_parameters = [];
    dimensions = [];
    instances = [];
    parameters = [];
    requires = [];
    ensures = [];
    failures = [];
    total = false;
    effects = [ "files" ];
    body = [ { Syntax.statement = Syntax.Return call; span = fn.span } ];
  }

let () =
  let syntax = L_language.Modules.load ~file:"../examples/csv_normalize.l" in
  let checked = Elaborate.check syntax in
  let report = Prove.run checked in
  ensure (Prove.success report) "CSV capacity and termination proofs";
  let record = Prove.json checked report in
  ensure (Prove.replay checked record) "CSV imported source replay";
  List.iter
    (fun (source, success) ->
      let program = Elaborate.parse_and_check ~file:"field-lengths.l" source in
      ensure (Prove.success (Prove.run program) = success) "independent dynamic field lengths")
    [
      ( "record Data do left:Bytes,right:Bytes end fn length(x:Data) returns(r:Nat) ensures r>=0 \
         do return size(x.left) end",
        true );
      ( "record Data do left:Bytes,right:Bytes end fn equal(x:Data) returns(r:Nat) ensures \
         size(x.left)==size(x.right) do return 0 end",
        false );
    ];
  with_file ".input" (fun input_path ->
      with_file ".output" (fun output_path ->
          let expr node = Syntax.expr Diagnostic.nowhere node in
          let path value = expr (Syntax.StringLiteral value)
          and number n = expr (Syntax.Number (Z.of_int n)) in
          let input = expr (Syntax.Perform ("files", "read", [ path input_path ])) in
          let probe = adapter syntax "csv_probe" "Csv::inspect" [ input ] in
          let convert name limit =
            adapter syntax name "CsvIO::normalize"
              [ path input_path; path output_path; number limit ]
          in
          let bad_byte =
            adapter syntax "csv_bad_byte" "Csv::inspect" [ expr (Syntax.Vector [ number 256 ]) ]
          in
          let small = convert "csv_small" 3 in
          let repeat =
            let call = (List.hd small.body).Syntax.statement in
            let call = match call with Syntax.Return x -> x | _ -> assert false in
            {
              small with
              name = "csv_repeat";
              body =
                [
                  {
                    Syntax.statement =
                      Syntax.Let (true, "attempt", Some (Syntax.Scalar Syntax.Nat), number 0);
                    span = Diagnostic.nowhere;
                  };
                  {
                    Syntax.statement =
                      Syntax.While
                        ( expr (Syntax.Binary (`Lt, expr (Syntax.Name "attempt"), number 80)),
                          [],
                          None,
                          [
                            { Syntax.statement = Syntax.Eval call; span = Diagnostic.nowhere };
                            {
                              Syntax.statement =
                                Syntax.Assign
                                  ( "attempt",
                                    expr
                                      (Syntax.Binary (`Plus, expr (Syntax.Name "attempt"), number 1))
                                  );
                              span = Diagnostic.nowhere;
                            };
                          ] );
                    span = Diagnostic.nowhere;
                  };
                  { Syntax.statement = Syntax.Return call; span = Diagnostic.nowhere };
                ];
            }
          in
          let checked =
            Elaborate.check
              {
                syntax with
                functions =
                  syntax.functions
                  @ [
                      probe;
                      convert "csv_convert" 4096;
                      small;
                      convert "csv_zero" 0;
                      bad_byte;
                      repeat;
                    ];
              }
          in
          let admitted = Prove.admit checked in
          let descriptor_count () = Array.length (Sys.readdir "/proc/self/fd") in
          let before = descriptor_count () in
          with_file ".probe" (fun probe_path ->
              with_file ".convert" (fun convert_path ->
                  with_file ".small" (fun small_path ->
                      with_file ".zero" (fun zero_path ->
                          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:probe_path
                            ~sanitize:true admitted ~entry:"csv_probe";
                          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:convert_path
                            ~sanitize:true admitted ~entry:"csv_convert";
                          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:small_path
                            ~sanitize:true admitted ~entry:"csv_small";
                          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:zero_path
                            ~sanitize:true admitted ~entry:"csv_zero";
                          let check_input input native =
                            let prediction = model input in
                            let result = expected prediction in
                            ensure
                              (run admitted "Csv::inspect" [ numbers (Array.to_list input) ]
                              = result)
                              "independent recursive CSV model";
                            if native then (
                              write input_path (text input);
                              ensure
                                (execute probe_path = Ok (Interpret.display result))
                                "sanitized native CSV grammar and position");
                            match prediction with
                            | Error _ -> ()
                            | Ok rows ->
                                let table =
                                  match
                                    run admitted "Csv::parse" [ numbers (Array.to_list input) ]
                                  with
                                  | Interpret.ResultValue (true, table) -> table
                                  | _ -> failwith "CSV parse inconsistent with inspect"
                                in
                                ensure
                                  (Interpret.display table = "Csv::Table{...}")
                                  "CSV table representation printing";
                                let normalized = encoded rows in
                                ensure
                                  (model (Array.of_list (bytes normalized)) = Ok rows)
                                  "independent canonical CSV model";
                                let limits =
                                  List.sort_uniq Int.compare
                                    [
                                      0;
                                      1;
                                      max 0 (String.length normalized - 1);
                                      String.length normalized;
                                      String.length normalized + 1;
                                    ]
                                in
                                List.iter
                                  (fun limit ->
                                    ensure
                                      (run admitted "Csv::encode" [ table; nat limit ]
                                      = encode_model rows limit)
                                      "CSV exact capacity boundary and first rejected chunk")
                                  limits;
                                ensure
                                  (run admitted "Csv::inspect" [ numbers (bytes normalized) ]
                                  = result)
                                  "CSV parse/encode roundtrip"
                          in
                          List.iter
                            (fun input -> check_input (Array.of_list (bytes input)) true)
                            [
                              "";
                              ",";
                              "\n";
                              "\r\n";
                              "a,";
                              "\"\"";
                              "\"a,b\",c\n";
                              "\"a\"\"b\"";
                              "\"a\r\nb\",\000\255\n";
                              "a\"b";
                              "\"a";
                              "\"a\"b";
                              "a\r";
                              "a\rb";
                              "\"\"\"";
                              "\"\"\"\"";
                              "\"a\",\"b\"\n\n";
                            ];
                          List.iter
                            (fun input -> check_input (Array.of_list input) false)
                            [
                              [ 256 ];
                              [ 34; 256 ];
                              [ 97; 44; 256 ];
                              [ 13; 256 ];
                              [ 34; 97; 34; 256 ];
                            ];
                          let alphabet = [| 97; 44; 34; 13; 10 |] in
                          let rec enumerate length prefix =
                            if length = 0 then check_input (Array.of_list (List.rev prefix)) true
                            else
                              Array.iter
                                (fun byte -> enumerate (length - 1) (byte :: prefix))
                                alphabet
                          in
                          for length = 0 to 4 do
                            enumerate length []
                          done;
                          let random = Random.State.make [| 0x435356; 0x51554f54 |] in
                          let alphabet = [| 'a'; 'b'; ','; '"'; '\r'; '\n'; '\000'; '\255' |] in
                          for _sample = 1 to 120 do
                            let rows =
                              List.init (Random.State.int random 5) (fun _ ->
                                  List.init
                                    (1 + Random.State.int random 4)
                                    (fun _ ->
                                      String.init (Random.State.int random 9) (fun _ ->
                                          alphabet.(Random.State.int random (Array.length alphabet)))))
                            in
                            check_input (Array.of_list (bytes (encoded rows))) true
                          done;
                          let verify_conversion source entry executable expected_result
                              expected_file =
                            write input_path source;
                            write output_path "sentinel";
                            ensure
                              (Interpret.display (run admitted entry []) = expected_result)
                              "CSV interpreted conversion result";
                            ensure
                              (read output_path = expected_file)
                              "CSV interpreted publication order";
                            write output_path "sentinel";
                            ensure
                              (execute executable = Ok expected_result)
                              "CSV native conversion result";
                            ensure (read output_path = expected_file) "CSV native publication order"
                          in
                          verify_conversion "a,\"b,c\"\n" "csv_convert" convert_path "Ok(11)"
                            "\"a\",\"b,c\"\r\n";
                          verify_conversion "a\"b" "csv_convert" convert_path
                            "Err(CsvIO::ParseError(Csv::UnexpectedQuote(1)))" "sentinel";
                          verify_conversion "\"\"" "csv_small" small_path
                            "Err(CsvIO::OutputLimit(4))" "sentinel";
                          verify_conversion "a" "csv_zero" zero_path "Err(CsvIO::OutputLimit(1))"
                            "sentinel";
                          verify_conversion "" "csv_zero" zero_path "Ok(0)" "";
                          write input_path "a,b\n";
                          let paths =
                            [ Interpret.Text input_path; Interpret.Text input_path; nat 4096 ]
                          in
                          ensure
                            (Interpret.display (run admitted "CsvIO::normalize" paths) = "Ok(9)")
                            "same-file CSV normalization result";
                          ensure
                            (read input_path = "\"a\",\"b\"\r\n")
                            "same-file CSV normalization data";
                          Sys.remove input_path;
                          write output_path "sentinel";
                          ensure
                            (Interpret.display (run admitted "csv_convert" [])
                            = "Err(CsvIO::ReadError(\"IoError\"))")
                            "CSV interpreted read error";
                          ensure
                            (execute convert_path = Ok "Err(CsvIO::ReadError(\"IoError\"))")
                            "CSV native read error";
                          ensure (read output_path = "sentinel") "read error opened destination";
                          write input_path "a";
                          Sys.remove output_path;
                          Unix.mkdir output_path 0o700;
                          Fun.protect
                            ~finally:(fun () -> Unix.rmdir output_path)
                            (fun () ->
                              ensure
                                (Interpret.display (run admitted "csv_convert" [])
                                = "Err(CsvIO::WriteError(\"IoError\"))")
                                "CSV interpreted write error";
                              ensure
                                (execute convert_path = Ok "Err(CsvIO::WriteError(\"IoError\"))")
                                "CSV native write error");
                          write output_path "sentinel";
                          write input_path "\"\"";
                          ensure
                            (Interpret.display (run admitted "csv_repeat" [])
                            = "Err(CsvIO::OutputLimit(4))")
                            "CSV repeated interpreted read/cleanup";
                          with_file ".repeat" (fun repeat_path ->
                              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:repeat_path
                                ~sanitize:true admitted ~entry:"csv_repeat";
                              ensure
                                (execute repeat_path = Ok "Err(CsvIO::OutputLimit(4))")
                                "CSV repeated native descriptor cleanup");
                          with_file ".invalid" (fun path ->
                              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:path
                                ~sanitize:true admitted ~entry:"csv_bad_byte";
                              ensure
                                (execute path = Ok "Err(Csv::InvalidByte(0))")
                                "CSV native invalid Nat byte");
                          let limits = { Interpret.default_limits with elements = 0 } in
                          ensure
                            (match
                               Interpret.run ~limits admitted ~entry:"Csv::inspect" [ numbers [] ]
                             with
                            | Error error ->
                                String.starts_with ~prefix:"ResourceExhausted" error.message
                            | _ -> false)
                            "CSV resource failure became a syntax error";
                          with_file ".limited" (fun path ->
                              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:path
                                ~sanitize:true ~limits admitted ~entry:"csv_probe";
                              ensure
                                (match execute path with
                                | Error error ->
                                    String.starts_with ~prefix:"ResourceExhausted" error
                                | _ -> false)
                                "CSV native resource failure became a syntax error");
                          ensure
                            (descriptor_count () = before)
                            "CSV interpreted file descriptor leak"))))));
  let no_access =
    [
      "import \"../stdlib/csv.l\" as C fn main() returns(r:C::Table) do return \
       C::Table{data=[],fieldEnds=[],rowEnds=[]} end";
      "import \"../stdlib/csv.l\" as C fn main(x:C::Table) returns(r:Bytes) do return x.data end";
    ]
  in
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Elaborate.parse_and_check ~file:"../examples/csv-client.l" source);
           false
         with Diagnostic.Error _ -> true)
        "CSV table representation access")
    no_access;
  Printf.printf "%d CSV grammar, model, capacity, file, and native checks passed\n" !checks
