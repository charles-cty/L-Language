open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let cases =
  [
    ("fn main() returns (r:I64[2]) do region work do return [3,7] end end", Ok "[3,7]");
    ( "fn main() returns (r:I64[2]) do var result=[1,2] region work do let local=[3,7] \
       result:=local end return result end",
      Ok "[3,7]" );
    ( "fn main() returns (r:I64[2]) do var result=[1,2] region outer do region inner do \
       result:=[3,7] end end return result end",
      Ok "[3,7]" );
    ( "fn main() returns (r:I64[2]) do region outer do var result=[1,2] region inner do \
       result:=[3,7] end return result end end",
      Ok "[3,7]" );
    ( "fn main() returns (r:I64[2]) do var result=[5,7] region work do borrow splitMut(result,1) \
       as (left,right) do fill(left,0) end end return result end",
      Ok "[0,7]" );
    ( "fn main() returns (r:I64[2]) do region outer do var result=[5,7] region inner do borrow \
       splitMut(result,1) as (left,right) do fill(right,0) end end return result end end",
      Ok "[5,0]" );
    ( "fn main() returns (r:I64[1]) do var result=[5,7] region work do borrow splitMut(result,1) \
       as (left,right) do return values(right) end end end",
      Ok "[7]" );
    ( "fn main() returns (r:I64[1]) do region outer do var result=[5,7] borrow splitMut(result,1) \
       as (left,right) do region inner do return values(left) end end end end",
      Ok "[5]" );
    ( "fn main() returns (r:(Result[I64[2],String],I64)) do var \
       result:Result[I64[2],String]=Err(\"initial\") region work do result:=Ok([3,7]) end return \
       (result,5) end",
      Ok "(Ok([3,7]),5)" );
    ( "fn main() returns (r:Result[I64[2],String]) do region outer do region inner do return \
       Ok([3,7]) end end end",
      Ok "Ok([3,7])" );
    ( "fn main() returns (r:I64) do region work do let local=[3,7] return handle errors:Fail[I64] \
       in if true then perform errors.fail(local[1]) else 0 end with return value=>value \
       fail(code)=>-code end end end",
      Ok "-7" );
    ( "fn main() returns (r:I64) do region outer do region inner do let local=[3,7] return \
       local[2] end end end",
      Error "BoundsError" );
    ( "fn main() returns (r:I64[2]) do var result=[1,2] region work do \
       result:=compress([true,false],[3,7]) end return result end",
      Error "ShapeMismatch" );
    ( "fn main() returns (r:Nat) do var i:Nat=0 region work do while i<7 do region iteration do \
       let values=iota(3) i:=i+1 end end end return i end",
      Ok "7" );
  ]

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-regions-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute executable arguments =
  with_file ".stdout" (fun output ->
      with_file ".stderr" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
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
          match status with
          | Unix.WEXITED 0 when read errors = "" -> Ok (String.trim (read output))
          | Unix.WEXITED 2 when read output = "" -> Error (String.trim (read errors))
          | _ -> failwith ("region native execution: " ^ read errors)))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let () =
  List.iteri
    (fun index (text, expected) ->
      let program = Elaborate.parse_and_check ~file:"regions.l" text in
      let admitted = Prove.admit program in
      let actual =
        match Interpret.run admitted ~entry:"main" [] with
        | Ok v -> Ok (Interpret.display v)
        | Error f -> Error f.message
      in
      ensure (matches expected actual) (Printf.sprintf "region interpreter case %d" index);
      with_file "" (fun executable ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true admitted
            ~entry:"main";
          ensure
            (matches expected (execute executable []))
            (Printf.sprintf "region native case %d" index)))
    cases;
  List.iter
    (fun text ->
      try
        ignore (Elaborate.parse_and_check ~file:"region-escape.l" text);
        failwith "expected region scope rejection"
      with Diagnostic.Error _ -> incr checks)
    [
      "fn main() returns (r:I64) do region work do let local=3 end return local end";
      "fn main() returns (r:I64) do region work do return work end end";
    ];
  let factory =
    Elaborate.parse_and_check ~file:"region-closure.l"
      "fn make() returns (r:I64 -> I64) do region work do let value:I64=7 return \
       fn(x:I64)=>value-x end end fn main() returns (r:I64) do return make()(2) end"
  in
  (match Interpret.run (Prove.admit factory) ~entry:"main" [] with
  | Ok value ->
      ensure (Interpret.display value = "5") "immutable closure snapshot survived region exit"
  | Error f -> failwith f.message);
  let correct =
    Elaborate.parse_and_check ~file:"region-proof.l"
      "fn choose() returns (r:Integer) ensures r==7 do var value:Integer=3 region work do value:=7 \
       end return value end"
  in
  ensure (Prove.success (Prove.run correct)) "region writes must reach the function postcondition";
  let wrong =
    Elaborate.parse_and_check ~file:"region-proof.l"
      "fn choose() returns (r:Integer) ensures r==3 do var value:Integer=3 region work do value:=7 \
       end return value end"
  in
  ensure
    (not (Prove.success (Prove.run wrong)))
    "region exit must not restore a stale symbolic value";
  let borrowed_write expected =
    Elaborate.parse_and_check ~file:"borrow-write.l"
      (Printf.sprintf
         "fn main() returns (r:Integer) ensures r==%d do var value:Integer=3 var a=[1] region work \
          do borrow splitMut(a,1) as (left,right) do value:=7 end end return value end"
         expected)
  in
  ensure
    (Prove.success (Prove.run (borrowed_write 7)))
    "borrow restoration lost a write to another outer binding";
  ensure
    (not (Prove.success (Prove.run (borrowed_write 3))))
    "borrow restoration allowed proof from stale outer state";
  let reclamation =
    Elaborate.parse_and_check ~file:"region-reclamation.l"
      "fn main() returns (r:Nat) do var i:Nat=0 var count:Nat=0 while i<128 do region iteration do \
       let values=iota(20000) count:=count+size(values) end i:=i+1 end return count end"
    |> Prove.admit
  in
  with_file "" (fun executable ->
      let limits = { Interpret.steps = 5_000_000; elements = 2_560_000 } in
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~limits reclamation
        ~entry:"main";
      ensure
        (execute "prlimit" [ "--as=67108864:67108864"; "--"; executable ] = Ok "2560000")
        "lexical regions must reclaim temporary storage under a 64 MiB address-space limit");
  Printf.printf "%d lexical-region, lifetime, cleanup, and native reclamation checks passed\n"
    !checks
