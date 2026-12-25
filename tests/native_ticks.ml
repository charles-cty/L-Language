open L_language
open Harness

let replace text before after =
  let size = String.length before in
  let rec find i =
    if i + size > String.length text then failwith "missing native entry budget"
    else if String.sub text i size = before then
      String.sub text 0 i ^ after ^ String.sub text (i + size) (String.length text - i - size)
    else find (i + 1)
  in
  find 0

let compile program executable =
  with_file ".c" (fun source ->
      Emit_c.write ~runtime:"../runtime/l_runtime.h" ~output:source program;
      write source
        (replace (read source)
           (Printf.sprintf "context.step_limit = %d;" Interpret.default_limits.steps)
           "context.step_limit = strtoull(getenv(\"L_TEST_TICKS\"),NULL,10);");
      let cc = Option.value (Sys.getenv_opt "CC") ~default:"cc" in
      let status, _, errors =
        execute cc
          [
            "-std=c11";
            "-O3";
            "-g";
            "-fsanitize=address,undefined";
            "-fno-omit-frame-pointer";
            source;
            "-o";
            executable;
          ]
      in
      ensure (status = Unix.WEXITED 0) errors)

let cases =
  [
    {|fun main() => (r:Nat) do
        var xs:Array[Nat,2]=[3,7]
        borrow mutView(xs) as v do
          var i:Nat=0
          while i<4 do
            let x=v[0]+v[1]
            if x<30 then v[0]:=x else v[1]:=i end
            i:=i+1
          end
          return v[0]+v[1]
        end
      end|};
    {|fun main() => (r:I64) do
        var xs:Array[I64,1]=[9223372036854775807]
        borrow mutView(xs) as v do return v[0]+1 end
      end|};
    {|fun main() => (r:Nat) do
        var xs:Array[Nat,1]=[3]
        borrow mutView(xs) as v do v[2]:=1/0 return 7 end
      end|};
    {|fun main() => (r:Nat) do
        buffer b:Nat capacity 1 do assert tryAppend(b,[3])
          borrow mutView(b) as v do
            return handle c:Reader[Nat] in perform c.get()
              with return x=>x get(k)=>k(v[0]+7) end
          end
        end
      end|};
  ]

let () =
  List.iteri
    (fun index source ->
      let program = parse_and_check ~file:"tick-boundaries.l" source |> Prove.admit in
      let lowered = Lower.lower program ~entry:"main" in
      let lowered =
        {
          lowered with
          functions = List.map L_language.Native_slots.simplify_function lowered.functions;
        }
      in
      let optimized =
        {
          lowered with
          functions = List.map L_language.Native_ticks.simplify_function lowered.functions;
        }
      in
      ensure (optimized <> lowered) "tick test must exercise batching";
      let allocate program =
        if Native_machine.required program then program
        else L_language.Native_slots.allocate program
      in
      with_file "" (fun before ->
          with_file "" (fun after ->
              compile (allocate lowered) before;
              compile (allocate optimized) after;
              let run executable steps =
                let env =
                  Array.to_list (Unix.environment ())
                  |> List.filter (fun s -> not (String.starts_with ~prefix:"L_TEST_TICKS=" s))
                in
                execute
                  ~env:(Array.of_list (Printf.sprintf "L_TEST_TICKS=%d" steps :: env))
                  executable []
              in
              (* Sweep every early boundary, then cover a complete loop and
                 the normal arithmetic/domain failure after enough steps. *)
              List.iter
                (fun steps ->
                  let reference = run before steps and actual = run after steps in
                  ensure (reference = actual)
                    (Printf.sprintf
                       "tick batching changed status, output, or location: case %d, limit %d" index
                       steps))
                (List.init 96 Fun.id @ [ 100; 150; 200; 300; 500; 1000 ]);
              let status, output, errors = run after 10000 in
              let expected = interpreted program in
              ensure
                (match expected with
                | Ok value -> status = Unix.WEXITED 0 && output = value && errors = ""
                | Error message ->
                    status = Unix.WEXITED 2 && output = ""
                    && String.starts_with ~prefix:message errors)
                "optimized native ticks differ from interpreter")))
    cases;
  Printf.printf
    "%d native tick boundary, failure-location, loop, effect, and domain checks passed\n" !checks
