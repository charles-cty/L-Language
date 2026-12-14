open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path text =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

let with_file suffix action =
  let path = Temp.file "l-cli-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute executable arguments =
  with_file ".stdout" (fun output ->
      with_file ".stderr" (fun errors ->
          let out = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let err = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close out;
                Unix.close err)
              (fun () ->
                let pid =
                  Unix.create_process executable
                    (Array.of_list (executable :: arguments))
                    Unix.stdin out err
                in
                snd (Unix.waitpid [] pid))
          in
          (status, read output, read errors)))

let lc arguments = execute "../bin/main.exe" arguments

let contains text part =
  let size = String.length part in
  let rec search offset =
    offset + size <= String.length text
    && (String.sub text offset size = part || search (offset + 1))
  in
  search 0

let diagnostics () =
  let status, help, errors = lc [ "--help" ] in
  ensure (status = Unix.WEXITED 0 && contains help "--verbose" && errors = "") "help status";
  let status, _, _ = lc [] in
  ensure (status = Unix.WEXITED 64) "missing command is a usage error";
  let proof flags = lc ([ "prove"; "../examples/positive_sorted.l" ] @ flags) in
  let status, output, errors = proof [] in
  ensure
    (status = Unix.WEXITED 0 && errors = "" && contains output "(k <= n)"
   && contains output "4 domain checks"
    && (not (String.contains output '#'))
    && not (contains output "domain of"))
    "concise proof";
  let status, output, _ = proof [ "--verbose" ] in
  ensure
    (status = Unix.WEXITED 0 && contains output "domain of" && contains output "dependencies:"
    && not (String.contains output '#'))
    "verbose proof";
  let status, output, errors = lc [ "prove"; "../examples/local_sum.l"; "--debug" ] in
  ensure
    (status = Unix.WEXITED 0 && String.contains output '#' && contains output "normalized:"
   && contains errors "(check-sat)")
    "debug proof";
  with_file ".sh" (fun solver ->
      write solver "#!/bin/sh\necho 'cvc5 interrupted by timeout.' >&2\nexit 1\n";
      Unix.chmod solver 0o700;
      let previous = Smt.executable () in
      Fun.protect
        ~finally:(fun () -> Unix.putenv "L_CVC5" previous)
        (fun () ->
          Unix.putenv "L_CVC5" solver;
          let status, output, errors = lc [ "prove"; "../examples/local_sum.l" ] in
          ensure
            (status = Unix.WEXITED 1 && contains output ": timeout:"
            && contains errors "solver time limit")
            "solver timeout distinct from unknown"));
  with_file ".l" (fun source ->
      with_file ".json" (fun report ->
          write source
            {|fn first[n:Nat](xs:I64[n]) returns(r:I64)
    requires n>=0
    requires n>0
do return xs[0] end|};
          let status, output, errors =
            lc
              [
                "run"; source; "--entry"; "first"; "--arg"; "[]"; "--development"; "--json"; report;
              ]
          in
          ensure
            (status = Unix.WEXITED 1 && output = ""
            && contains errors ":3:14: precondition is false"
            && contains errors "call: first([])" && contains errors "inferred: n = 0"
            && contains errors "instantiated: (0 > 0)")
            ("call diagnostic: " ^ errors);
          let open Yojson.Basic.Util in
          let failure = Yojson.Basic.from_file report |> member "diagnostics" |> index 0 in
          ensure
            (failure |> member "outcome" |> to_string = "disproved"
            && failure |> member "location" |> member "line" |> to_int = 3)
            "rejection JSON";
          write source "fn main() returns (r:I64) ensures r>0 do return 0 end";
          let status, _, errors = lc [ "prove"; source; "--json"; report ] in
          ensure
            (status = Unix.WEXITED 1 && contains errors "returned: r = 0"
           && contains errors "result: false"
            && Yojson.Basic.from_file report |> member "goals" |> index 0 |> member "outcome"
               |> to_string = "disproved")
            "concrete counterexample";
          write source "fn f(x:Integer) returns(r:Integer) ensures r>0 do return x end";
          let status, output, _ = lc [ "prove"; source ] in
          ensure
            (status = Unix.WEXITED 1 && contains output "unknown"
            && not (contains output "disproved"))
            "a symbolic obligation has no concrete witness";
          let unused = "fn unused() returns(r:Integer) ensures r>0 do return 0 end " in
          write source (unused ^ "fn main() returns(r:Nat) ensures r==7 do return 7 end");
          let status, output, _ = lc [ "run"; source ] in
          ensure (status = Unix.WEXITED 1 && output = "") "default whole program";
          let status, output, errors = lc [ "run"; source; "--reachable-only" ] in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = "7" && errors = "")
            "selected scope";
          let status, _, _ = lc [ "prove"; source; "--reachable-only"; "--json"; report ] in
          ensure
            (status = Unix.WEXITED 0
            && Yojson.Basic.from_file report |> member "reachable_from" |> to_string = "main")
            "explicit report scope";
          let status, _, _ = lc [ "replay"; source; "--reachable-only"; "-o"; report ] in
          ensure (status = Unix.WEXITED 0) "scoped replay";
          let status, _, _ = lc [ "replay"; source; "-o"; report ] in
          ensure (status = Unix.WEXITED 1) "scoped report is not a whole-program proof";
          with_file ".exe" (fun exe ->
              let status, _, errors = lc [ "build"; source; "--reachable-only"; "-o"; exe ] in
              ensure (status = Unix.WEXITED 0) ("skip unreachable native Integer: " ^ errors);
              write source
                "fn main() returns(r:Nat) do var i:Nat=0 while i<2 do i:=i+1 end return i end";
              let status, _, errors = lc [ "run"; source; "--steps"; "1" ] in
              ensure
                (status = Unix.WEXITED 2 && contains errors source && contains errors "step budget"
               && contains errors "in main"
                && not (contains errors "<internal>"))
                "interpreter step location";
              let status, _, errors = lc [ "build"; source; "--steps"; "1"; "-o"; exe ] in
              ensure (status = Unix.WEXITED 0) errors;
              let status, _, errors = execute exe [] in
              ensure
                (status = Unix.WEXITED 2 && contains errors source && contains errors "limit 1"
               && contains errors "in main")
                ("native step location: " ^ errors));
          write source
            (unused
           ^ "fn middle() returns(r:Integer) do return unused() end fn main() returns(r:Integer) \
              do return middle() end");
          let status, _, _ = lc [ "run"; source; "--reachable-only" ] in
          ensure (status = Unix.WEXITED 1) "transitive callee still needs proof";
          write source
            "fn bad(x:I64) returns(r:I64) ensures r>0 do return x end fn main() returns(r:I64) do \
             let transform=fn(value:I64)=>bad(value) return transform(1) end";
          let status, _, errors = lc [ "run"; source; "--reachable-only" ] in
          ensure
            (status = Unix.WEXITED 1 && contains errors "postcondition")
            "call inside a closure";
          write source "fn use(input:I64) returns(result:I64) requires input>0 do return input end";
          let status, output, _ =
            lc
              [
                "prove";
                source;
                "--entry";
                "use";
                "--arg";
                "1";
                "--reachable-only";
                "--json";
                report;
              ]
          in
          ensure
            (status = Unix.WEXITED 0
            && (not (contains output "cli_entry_"))
            && Yojson.Basic.from_file report |> member "reachable_from" |> to_string = "use")
            "adapter preserves the selected source entry";
          write source "fn unused() do have false by arithmetic end fn main() do end";
          let status, _, _ = lc [ "run"; source; "--development"; "--reachable-only" ] in
          ensure (status = Unix.WEXITED 1) "unreachable hard admission obligation"))

let () =
  diagnostics ();
  List.iter
    (fun program ->
      with_file ".l" (fun path ->
          write path program;
          with_file ".exe" (fun output ->
              List.iter
                (fun args ->
                  let status, _, message = lc (args @ [ "-o"; output ]) in
                  ensure
                    (status <> Unix.WEXITED 0
                    && String.ends_with ~suffix:"execution rejected" (String.trim message))
                    ("admission did not reject an invalid call: " ^ message))
                [
                  [ "check"; path ];
                  [ "run"; path ];
                  [ "build"; path; "--development"; "--runtime"; "../runtime/l_runtime.h" ];
                ])))
    [
      "fn need(ok:Bool) requires ok do end fn main() do let a=map(fn(v:I64)=>true,[3,7]) \
       need(a[[0]]==a[[0,1]]) end";
      "fn need(i:Nat) requires i==0 do end fn main() do var i:Nat=0 while i<1 invariant i==0 do \
       i:=i+1 end need(i) end";
      "fn need(i:Nat) requires i==0 do end fn main() do var i:Nat=0 while i<2 invariant i==0 do \
       need(i) i:=i+1 end end";
      "fn need(i:Nat) requires i==0 do end fn main() do var i:Nat=1 while i<1 invariant i==0 do \
       i:=i+1 end need(i) end";
      "fn need(i:Nat) requires i==0 do end fn main() do var i:Nat=0 while i<1 invariant i==0 do \
       while false invariant false do i:=9 end i:=1 end need(i) end";
    ];
  let status, output, _ =
    lc [ "run"; "../examples/positive_sorted.l"; "--entry"; "positiveSorted"; "--arg"; "[]" ]
  in
  ensure (status = Unix.WEXITED 0 && String.trim output = "[]") "CLI entry adapter for empty vector";
  let matrix_arguments = [ "--entry"; "roundTrip"; "--arg"; "reshape([2,3],[1,2,3,4,5,6])" ] in
  let status, output, _ = lc ([ "run"; "../examples/array_layout.l" ] @ matrix_arguments) in
  ensure
    (status = Unix.WEXITED 0 && String.trim output = "reshape([2,3],[1,2,3,4,5,6])")
    "CLI adapter must retain matrix shape";
  with_file ".out" (fun output ->
      let status, _, errors =
        lc
          ([
             "build";
             "../examples/array_layout.l";
             "--runtime";
             "../runtime/l_runtime.h";
             "--sanitize";
             "-o";
             output;
           ]
          @ matrix_arguments)
      in
      ensure (status = Unix.WEXITED 0) ("native matrix entry adapter: " ^ errors);
      let status, value, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0
        && String.trim value = "reshape([2,3],[1,2,3,4,5,6])"
        && errors = "")
        "sanitized matrix CLI result must outlive scratch storage");
  with_file ".json" (fun report ->
      let status, _, _ = lc [ "prove"; "../examples/local_sum.l"; "--json"; report ] in
      ensure (status = Unix.WEXITED 0) "CLI loop proof";
      let status, _, _ = lc [ "replay"; "../examples/local_sum.l"; "-o"; report ] in
      ensure (status = Unix.WEXITED 0) "CLI proof replay");
  with_file ".l" (fun source ->
      with_file ".out" (fun output ->
          write source
            {|total fn main() returns(r:I64) ensures r==7 do
    let a:I64[1]=[7]
    let unused=a[1]
    return 7
end|};
          with_file ".json" (fun report ->
              let status, summary, errors = lc [ "prove"; source; "--json"; report ] in
              ensure
                (status = Unix.WEXITED 1
                && contains summary "1/2 runtime checks proved"
                && contains errors ":3:16: runtime check unproved"
                && contains errors "E2501")
                ("total bounds diagnostic: " ^ errors);
              let open Yojson.Basic.Util in
              let goals = Yojson.Basic.from_file report |> member "goals" |> to_list in
              let has kind status =
                List.exists
                  (fun goal ->
                    goal |> member "kind" |> to_string = kind
                    && goal |> member "status" |> to_string = status)
                  goals
              in
              ensure
                (has "runtime_check" "unproved" && has "postcondition" "proved"
               && has "termination" "proved")
                "independent proof outcomes");
          List.iter
            (fun arguments ->
              let status, _, errors = lc arguments in
              ensure
                (status = Unix.WEXITED 1 && contains errors "E2501")
                "unproved total runtime check must block normal execution")
            [
              [ "run"; source ];
              [ "build"; source; "--runtime"; "../runtime/l_runtime.h"; "-o"; output ];
            ];
          let status, _, errors = lc [ "run"; source; "--development" ] in
          ensure
            (status = Unix.WEXITED 2 && contains errors "W2001" && contains errors "BoundsError")
            "deferred bounds proof retains the runtime guard";
          write source "fn main() returns (r:I64) ensures r==2 do return 1 end";
          let status, _, _ = lc [ "prove"; source ] in
          ensure (status = Unix.WEXITED 1) "false contract should remain unproved";
          let status, value, _ = lc [ "run"; source ] in
          ensure
            (status = Unix.WEXITED 1 && value = "")
            "normal run should reject an unproved contract";
          let status, value, warnings = lc [ "run"; source; "--development" ] in
          ensure
            (status = Unix.WEXITED 0
            && String.trim value = "1"
            && contains warnings "defers 1 unproved")
            "development run should allow an unproved functional contract";
          let status, _, _ =
            lc [ "build"; source; "--runtime"; "../runtime/l_runtime.h"; "-o"; output ]
          in
          ensure (status = Unix.WEXITED 1) "normal build should reject an unproved contract";
          let status, _, warnings =
            lc
              [
                "build";
                source;
                "--runtime";
                "../runtime/l_runtime.h";
                "--development";
                "--sanitize";
                "-o";
                output;
              ]
          in
          ensure
            (status = Unix.WEXITED 0 && contains warnings "defers 1 unproved")
            "development build of an unproved functional contract";
          let status, value, errors = execute output [] in
          ensure
            (status = Unix.WEXITED 0 && String.trim value = "1" && errors = "")
            "sanitized native execution";
          write source "fn main() returns (r:I64) do let x:I64[0]=[] return x[0] end";
          let status, _, _ = lc [ "run"; source ] in
          ensure (status = Unix.WEXITED 2) "interpreted bounds failure";
          let status, _, _ =
            lc
              [
                "build";
                source;
                "--runtime";
                "../runtime/l_runtime.h";
                "--development";
                "--sanitize";
                "-o";
                output;
              ]
          in
          ensure (status = Unix.WEXITED 0) "native checked access compilation";
          let status, _, errors = execute output [] in
          ensure
            (status = Unix.WEXITED 2 && String.trim errors = "BoundsError")
            "sanitized native bounds failure and cleanup";
          write source "fn main() returns (r:I64[3]) do return [1,2,3] end";
          let status, _, _ = lc [ "run"; source; "--elements"; "2" ] in
          ensure (status = Unix.WEXITED 2) "interpreted allocation failure";
          let status, _, _ =
            lc
              [
                "build";
                source;
                "--runtime";
                "../runtime/l_runtime.h";
                "--elements";
                "2";
                "--sanitize";
                "-o";
                output;
              ]
          in
          ensure (status = Unix.WEXITED 0) "allocation guard compilation";
          let status, _, errors = execute output [] in
          ensure
            (status = Unix.WEXITED 2 && String.starts_with ~prefix:"ResourceExhausted" errors)
            "native allocation failure and cleanup"));
  with_file ".l" (fun source ->
      with_file ".out" (fun executable ->
          with_file ".input" (fun input ->
              with_file ".copy" (fun copy ->
                  let argument path = Yojson.Basic.to_string (`String path) in
                  let payload = "A\000\255\nL language\n" in
                  write input payload;
                  let args =
                    [ "--entry"; "copyBytes"; "--arg"; argument input; "--arg"; argument copy ]
                  in
                  let status, value, _ = lc ([ "run"; "../examples/file_copy.l" ] @ args) in
                  ensure
                    (status = Unix.WEXITED 0
                    && String.trim value = string_of_int (String.length payload)
                    && read copy = payload)
                    "interpreter binary file copy";
                  let status, _, errors =
                    lc
                      ([
                         "build";
                         "../examples/file_copy.l";
                         "--sanitize";
                         "--runtime";
                         "../runtime/l_runtime.h";
                         "-o";
                         executable;
                       ]
                      @ args)
                  in
                  ensure (status = Unix.WEXITED 0) ("native file copy compilation: " ^ errors);
                  write copy "";
                  let status, value, errors = execute executable [] in
                  ensure
                    (status = Unix.WEXITED 0
                    && String.trim value = string_of_int (String.length payload)
                    && read copy = payload
                    && errors = "")
                    "sanitized binary file copy";
                  let budget = String.length input in
                  write source
                    (Printf.sprintf
                       "fn main() returns (r:Bytes) effects { files } do return perform \
                        files.read(%s) end"
                       (argument input));
                  let status, _, _ = lc [ "run"; source; "--elements"; string_of_int budget ] in
                  ensure (status = Unix.WEXITED 2)
                    "interpreter read allocation failure after file open";
                  let status, _, _ =
                    lc
                      [
                        "build";
                        source;
                        "--sanitize";
                        "--runtime";
                        "../runtime/l_runtime.h";
                        "--elements";
                        string_of_int budget;
                        "-o";
                        executable;
                      ]
                  in
                  ensure (status = Unix.WEXITED 0) "read failure compilation";
                  let status, _, errors = execute executable [] in
                  ensure
                    (status = Unix.WEXITED 2
                    && String.starts_with ~prefix:"ResourceExhausted" errors
                    && not
                         (String.contains errors '\n'
                         && List.length (String.split_on_char '\n' errors) > 2))
                    "file close and arena cleanup after allocation failure";
                  write source
                    (Printf.sprintf
                       "fn main() effects { files } do perform files.write(%s,[256]) end"
                       (argument copy));
                  write copy "preserved";
                  let status, _, _ = lc [ "run"; source ] in
                  ensure
                    (status = Unix.WEXITED 2 && read copy = "preserved")
                    "invalid byte must not truncate output";
                  let status, _, _ =
                    lc
                      [
                        "build";
                        source;
                        "--sanitize";
                        "--runtime";
                        "../runtime/l_runtime.h";
                        "-o";
                        executable;
                      ]
                  in
                  ensure (status = Unix.WEXITED 0) "invalid byte guard compilation";
                  let status, _, errors = execute executable [] in
                  ensure
                    (status = Unix.WEXITED 2
                    && String.trim errors = "DomainError: byte outside 0..255"
                    && read copy = "preserved")
                    "native byte guard before file open"))));
  Printf.printf "%d CLI and sanitized native checks passed\n" !checks
