open L_language
open Harness

let execute ?(allocation = 0) ?(close = 0) executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
          and stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let environment =
            Array.to_list (Unix.environment ())
            |> List.filter (fun entry -> not (String.starts_with ~prefix:"L_TEST_" entry))
          in
          let environment =
            Array.of_list
              (environment
              @ [
                  "L_TEST_ALLOC_FAIL_AT=" ^ string_of_int allocation;
                  "L_TEST_CLOSE_FAIL_AT=" ^ string_of_int close;
                ])
          in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close stdout;
                Unix.close stderr)
              (fun () ->
                let pid =
                  Unix.create_process_env executable
                    (Array.of_list (executable :: arguments))
                    environment Unix.stdin stdout stderr
                in
                snd (Unix.waitpid [] pid))
          in
          (status, String.trim (read output), String.trim (read errors))))

let compile source executable =
  let cc = Option.value (Sys.getenv_opt "CC") ~default:"cc" in
  let arguments =
    [
      "-std=c11";
      "-O1";
      "-g";
      "-Wall";
      "-Wextra";
      "-Werror";
      "-Wno-unused-function";
      "-Wno-unused-variable";
      "-Wno-unused-parameter";
      "-Wno-unused-label";
      "-Wframe-larger-than=8192";
      "-fsanitize=address,undefined";
      "-fno-omit-frame-pointer";
      source;
      "allocation_tracker.c";
      "-Wl,--wrap=malloc,--wrap=calloc,--wrap=free,--wrap=fopen,--wrap=fclose";
      "-o";
      executable;
    ]
  in
  let status, output, errors = execute cc arguments in
  ensure
    (status = Unix.WEXITED 0 && output = "" && errors = "")
    ("fault-injection C compilation: " ^ errors)

type report = {
  attempts : int;
  failed_kind : int;
  allocations_at_failure : int;
  files_at_failure : int;
  opened : int;
  close_failed : int;
}

let report errors =
  let lines = String.split_on_char '\n' errors in
  match List.rev lines with
  | final :: previous ->
      let parsed =
        Scanf.sscanf final
          "L_FAULT_REPORT attempts=%d failed_kind=%d allocations=%d files=%d \
           allocations_at_failure=%d files_at_failure=%d opened=%d closed=%d close_failed=%d%!"
          (fun
            attempts
            failed_kind
            allocations
            files
            allocations_at_failure
            files_at_failure
            opened
            closed
            close_failed
          ->
            ensure
              (allocations = 0 && files = 0 && opened = closed)
              "native failure leaked memory or file ownership";
            {
              attempts;
              failed_kind;
              allocations_at_failure;
              files_at_failure;
              opened;
              close_failed;
            })
      in
      (parsed, String.concat "\n" (List.rev previous))
  | [] -> failwith "missing allocation tracker report"

let tracker_tests input =
  with_file "" (fun executable ->
      compile "allocation_tracker_probe.c" executable;
      List.iter
        (fun allocation ->
          let status, output, errors = execute ~allocation executable [ "clean" ] in
          let record, diagnostic = report errors in
          ensure
            (status = Unix.WEXITED (if allocation = 0 then 0 else 2)
            && output = "" && diagnostic = ""
            && (record.attempts = if allocation = 0 then 2 else allocation)
            && record.failed_kind = allocation)
            "independent tracker allocation/free control")
        [ 0; 1; 2 ];
      List.iter
        (fun (allocation, arguments, diagnostic) ->
          let status, output, errors = execute ~allocation executable arguments in
          ensure
            (status = Unix.WEXITED 3 && output = "" && errors = "L_FAULT_ERROR " ^ diagnostic)
            "allocation tracker missed an intentional ownership violation")
        [
          (0, [ "leak" ], "live allocations at exit");
          (0, [ "double-free" ], "duplicate or untracked free");
          (1, [ "cleanup-allocation" ], "allocation during failure cleanup");
          (0, [ "file-leak"; input ], "open files at exit");
          (0, [ "double-close"; input ], "duplicate or untracked close");
        ])

let adapter (syntax : Syntax.program) entry arguments =
  let target = List.find (fun (fn : Syntax.function_decl) -> fn.name = entry) syntax.functions in
  let at = target.span in
  let expression node = Syntax.expr at node in
  let call = expression (Syntax.Call (expression (Syntax.Name entry), arguments)) in
  let native_entry =
    {
      target with
      name = "faultEntry";
      parameters = [];
      body = [ { Syntax.span = at; statement = Syntax.Return call } ];
    }
  in
  Elaborate.check { syntax with functions = syntax.functions @ [ native_entry ] } |> Prove.admit

let outcome admitted =
  match Interpret.run admitted ~entry:"faultEntry" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let check_outcome expected status output diagnostic =
  match expected with
  | Ok value -> status = Unix.WEXITED 0 && output = value && diagnostic = ""
  | Error error -> status = Unix.WEXITED 2 && output = "" && diagnostic = error

type coverage = {
  mutable metadata : bool;
  mutable data : bool;
  mutable live_prefix : bool;
  mutable open_file_metadata : bool;
  mutable open_file_data : bool;
  mutable after_close_error : bool;
  mutable failures : int;
}

let sweep coverage executable ~close expected =
  let status, output, errors = execute ~close executable [] in
  let baseline, diagnostic = report errors in
  ensure
    (check_outcome expected status output diagnostic)
    ("fault baseline differs from expected source behavior: " ^ output ^ errors);
  ensure (baseline.failed_kind = 0 && baseline.attempts > 0) "no native allocations observed";
  ensure (baseline.close_failed = close) "requested file-close failure did not occur";
  for allocation = 1 to baseline.attempts do
    let status, output, errors = execute ~allocation ~close executable [] in
    let record, diagnostic = report errors in
    let expected_error =
      if record.failed_kind = 1 then "ResourceExhausted: allocation record"
      else "ResourceExhausted: allocation"
    in
    ensure
      (record.attempts = allocation
      && (record.failed_kind = 1 || record.failed_kind = 2)
      && check_outcome (Error expected_error) status output diagnostic)
      (Printf.sprintf "allocation %d did not fail and clean up exactly: %s" allocation errors);
    coverage.metadata <- coverage.metadata || record.failed_kind = 1;
    coverage.data <- coverage.data || record.failed_kind = 2;
    coverage.live_prefix <- coverage.live_prefix || record.allocations_at_failure > 2;
    coverage.open_file_metadata <-
      coverage.open_file_metadata || (record.files_at_failure > 0 && record.failed_kind = 1);
    coverage.open_file_data <-
      coverage.open_file_data || (record.files_at_failure > 0 && record.failed_kind = 2);
    coverage.after_close_error <- coverage.after_close_error || record.close_failed > 0;
    coverage.failures <- coverage.failures + 1
  done;
  (* The first ordinal beyond the observed path must preserve normal behavior. *)
  let status, output, errors = execute ~allocation:(baseline.attempts + 1) ~close executable [] in
  let after, diagnostic = report errors in
  ensure
    (after.failed_kind = 0
    && after.attempts = baseline.attempts
    && check_outcome expected status output diagnostic)
    "allocation ordinal beyond the path changed source behavior";
  baseline

let () =
  with_file ".input" (fun input ->
      with_file ".output" (fun output ->
          write input "A\000\255\n";
          tracker_tests input;
          let syntax = L_language.Modules.load ~file:"../examples/allocation_safety.l" in
          ensure
            (Prove.success (Prove.run (Elaborate.check syntax)))
            "allocation safety example has an unproved contract or assertion";
          let coverage =
            {
              metadata = false;
              data = false;
              live_prefix = false;
              open_file_metadata = false;
              open_file_data = false;
              after_close_error = false;
              failures = 0;
            }
          in
          let path value = Syntax.expr Diagnostic.nowhere (Syntax.StringLiteral value) in
          List.iter
            (fun (entry, arguments, expected, close_expected) ->
              let admitted = adapter syntax entry arguments in
              ensure
                (outcome admitted = expected)
                ("independent interpreter baseline: " ^ entry ^ ": " ^ describe (outcome admitted));
              with_file ".c" (fun source ->
                  with_file "" (fun executable ->
                      let lowered =
                        L_language.Lower.lower admitted ~entry:"faultEntry"
                        |> L_language.Native_slots.allocate
                      in
                      Emit_c.write ~runtime:"../runtime/l_runtime.h" ~output:source lowered;
                      compile source executable;
                      let baseline = sweep coverage executable ~close:0 expected in
                      (match close_expected with
                      | None -> ()
                      | Some expected ->
                          ensure (baseline.opened = 1)
                            "file case did not acquire exactly one handle";
                          ignore (sweep coverage executable ~close:1 expected));
                      if entry = "writeFile" then
                        ensure
                          (read output = "A\000\255\n")
                          "close error lost completed file writes")))
            [
              ("nestedResult", [], Ok "Data(Batch{rows=[[0,1,2],[1,2,3]],label=\"rows\"})", None);
              ("main", [], Ok "[3,7,11]", None);
              ("bufferGrowth", [], Ok "[17,7,19]", None);
              ("failurePromotion", [], Ok "[17,7,11]", None);
              ("partialConstruction", [], Error "DivisionByZero", None);
              ("rankCells", [], Ok "reshape([2,3],[5,9,13,18,22,24])", None);
              ("readFile", [ path input ], Ok "Ok([65,0,255,10])", Some (Ok "Err(\"IoError\")"));
              ("readTerminal", [ path input ], Ok "[65,0,255,10]", Some (Error "IoError"));
              ("writeFile", [ path output ], Ok "Ok(())", Some (Ok "Err(\"IoError\")"));
            ];
          List.iter
            (fun source ->
              let program = parse_and_check source |> Prove.admit in
              let expected = interpreted program in
              with_file ".c" (fun source ->
                  with_file "" (fun executable ->
                      let lowered = Lower.lower program ~entry:"main" in
                      let lowered =
                        if Native_machine.required lowered then lowered
                        else Native_slots.allocate lowered
                      in
                      Emit_c.write ~runtime:"../runtime/l_runtime.h" ~output:source lowered;
                      compile source executable;
                      ignore (sweep coverage executable ~close:0 expected))))
            [
              "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {e} do buffer \
               b:Nat capacity 3 do return perform e.ask()+2 end end fun main() => (r:Nat) do \
               return handle e:Ask in get[e]() with return x=>x*3 ask(k)=>k(5)+1 end end";
              "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {e} do buffer \
               b:Nat capacity 3 do return perform e.ask()+2 end end fun main() => (r:Nat) do \
               return handle e:Ask in get[e]() with return x=>x ask(k)=>7 end end";
              {|fun main() => (r:Bytes) do
                  store ready:affine fn(Bytes)->Bytes do
                    let first:Bytes=handle a:Reader[Bytes] in do
                      buffer b:Nat capacity 2 do return perform a.get() end
                    end with return x=>x get(k)=>do storePush(ready,k) return [] end end
                    let next=storeTake(ready,0)
                    return next([1,2])
                  end end|};
              "fun copy(n:Nat) => (r:Bytes) do if n==0 then return [] else return \
               concat([n],copy(n-1)) end end fun main() => (r:Bytes) do return copy(3) end";
              {|fun apply(f:fn(borrow mut MutSlice[Nat])->(),v:borrow mut MutSlice[Nat]) do return f(v) end
                fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
                  assert tryAppend(b,[3,7]) borrow bufferView(b) as v do
                    apply(fun(x:borrow mut MutSlice[Nat])=>fill(x,17),v)
                  end return bufferValues(b)
                end end|};
              {|fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
                  assert tryAppend(b,[3,7])
                  let n:Nat=handle e:Fail[Nat] in do
                    let f=fun(x:borrow mut Buffer[Nat])=>do
                      bufferReserve(x,4)
                      borrow bufferView(x) as v do fill(v,17) return perform e.fail(7) end
                    end
                    return f(b)
                  end with return x=>0 fail(n)=>n end
                  assert tryAppend(b,[n]) return bufferValues(b)
                end end|};
              {|fun main() => (r:Array[Array[Nat,2],2]) do
                  let row=iota(2)
                  var rows=[row,row]
                  let saved=rows
                  rows:=update(rows,1,update(rows[1],0,5))
                  rows:=update(rows,0,update(rows[1],1,9))
                  assert saved[1][0]==0
                  return rows
                end|};
              {|fun make() => (r:Bytes) do region inner do
                  let a=iota(4)
                  return a
                end end
                fun main() => (r:(Bytes,Bytes)) do
                  var a=make()
                  let saved=a
                  a:=update(a,2,7)
                  var i:Nat=0
                  while i<size(iota(2)) do
                    a:=update(a,i,8)
                    i:=i+1
                  end
                  return (saved,a)
                end|};
              {|fun make(f:fn(borrow mut MutSlice[Nat])->Nat) => (r:Nat) do
                  var xs:Array[Nat,2]=[3,7]
                  borrow splitMutChecked(xs,1) as (a,b) do return f(b) end
                end
                fun main() => (r:Nat) do return make(fun(v:borrow mut MutSlice[Nat])=>do
                  viewWrite(v,0,19) return v[0]
                end) end|};
            ];
          ensure coverage.metadata "allocation-record failure was not exercised";
          ensure coverage.data "allocation-data failure was not exercised";
          ensure coverage.live_prefix
            "failure with an existing initialized prefix was not exercised";
          ensure coverage.open_file_metadata "metadata failure with an open file was not exercised";
          ensure coverage.open_file_data "data failure with an open file was not exercised";
          ensure coverage.after_close_error
            "allocation failure after a close error was not exercised";
          Printf.printf
            "%d physical allocation failures and %d cleanup, close, and native checks passed\n"
            coverage.failures !checks))
