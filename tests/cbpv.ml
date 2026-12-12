open L_language

(* These cases distinguish lazy branches from eager evaluation and left-to-right
   computation from argument reordering. Scalar results isolate allocation in
   the selected branch from result copying in the native arena. *)
let cases =
  [
    ( "fn need(n:Nat) returns(r:Nat) requires size(iota(n))==n do return n end fn main() \
       returns(r:Nat) do return need(3) end",
      Ok "3",
      0 );
    ("fn main() returns(r:Nat) requires false do return 7 end", Error "PreconditionFailed", 0);
    ("fn main() returns (r:Bool) do return false and (1/0==0) end", Ok "false", 0);
    ("fn main() returns (r:Bool) do return true and (1/0==0) end", Error "DivisionByZero", 0);
    ("fn main() returns (r:Bool) do return true or (1/0==0) end", Ok "true", 0);
    ("fn main() returns (r:Bool) do return false or (1/0==0) end", Error "DivisionByZero", 0);
    ("fn main() returns (r:Bool) do return false implies (1/0==0) end", Ok "true", 0);
    ("fn main() returns (r:Bool) do return true implies (1/0==0) end", Error "DivisionByZero", 0);
    ("fn main() returns (r:Nat) do return if true then 7 else sum(iota(100)) end end", Ok "7", 0);
    ( "fn main() returns (r:Nat) do return if false then 7 else sum(iota(100)) end end",
      Error "ResourceExhausted",
      0 );
    ( "fn main() returns (r:I64) do return max(1/0,9223372036854775807+1) end",
      Error "DivisionByZero",
      0 );
    ("fn main() returns (r:I64) do return max(9223372036854775807+1,1/0) end", Error "Overflow", 0);
    ( "fn main() returns (r:I64) do return handle errors:Fail[I64] in max(if true then perform \
       errors.fail(7) else 0 end,1/0) with return value=>value fail(code)=>-code end end",
      Ok "-7",
      0 );
    ( "fn main() returns (r:I64) do return handle errors:Fail[I64] in max(1/0,if true then perform \
       errors.fail(7) else 0 end) with return value=>value fail(code)=>-code end end",
      Error "DivisionByZero",
      0 );
    ( "fn main() returns (r:I64) do return handle config:Reader[I64] in perform \
       config.get()-2*perform config.get() with return value=>value+1 get() resume k=>resume \
       k(2+3) end end",
      Ok "-4",
      0 );
    ( "fn main() returns (r:I64) do return handle outer:Reader[I64] in (handle inner:Reader[I64] \
       in perform outer.get()-perform inner.get() with return value=>value*3 get() resume \
       k=>resume k(2) end) with return value=>value+1 get() resume k=>resume k(7) end end",
      Ok "16",
      0 );
    ( "fn main() returns (r:I64) do var x:I64=2 var i:Nat=0 while i<4 do x:=x*2-1 i:=i+1 end \
       return x end",
      Ok "17",
      0 );
    ( "fn main() returns (r:I64[2]) do return if true then [1,2] else compress([true,false],[3,4]) \
       end end",
      Ok "[1,2]",
      16 );
    ( "fn main() returns (r:I64[2]) do return if false then [1,2] else \
       compress([true,false],[3,4]) end end",
      Error "ShapeMismatch",
      16 );
    ( "fn main() returns (r:I64) do return handle errors:Fail[I64] in if perform errors.fail(7) \
       then 2 else 3 end with return value=>value fail(code)=>-code end end",
      Ok "-7",
      0 );
    ("fn main() returns (r:Bool) do return exists x in [0,1]. x==0 or (1/x==0) end", Ok "true", 2);
    ("fn main() returns (r:Bool) do return forall x in [0,1]. x!=0 and (1/x==0) end", Ok "false", 2);
  ]

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let () =
  List.iteri
    (fun index (source, expected, elements) ->
      let program = Elaborate.parse_and_check ~file:"cbpv.l" source in
      let admitted = Prove.admit program in
      let limits = { Interpret.steps = 100_000; elements } in
      let actual =
        match Interpret.run ~limits admitted ~entry:"main" [] with
        | Ok v -> Ok (Interpret.display v)
        | Error f -> Error f.message
      in
      if not (matches expected actual) then
        failwith (Printf.sprintf "CBPV interpreter case %d disagrees with the semantic model" index);
      let executable = Temp.file "l-cbpv-" "" in
      let output = Temp.file "l-cbpv-" ".stdout" in
      let errors = Temp.file "l-cbpv-" ".stderr" in
      Fun.protect
        ~finally:(fun () -> List.iter Sys.remove [ executable; output; errors ])
        (fun () ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true ~limits
            admitted ~entry:"main";
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close stdout;
                Unix.close stderr)
              (fun () ->
                let pid =
                  Unix.create_process executable [| executable |] Unix.stdin stdout stderr
                in
                snd (Unix.waitpid [] pid))
          in
          let actual =
            match status with
            | Unix.WEXITED 0 when read errors = "" -> Ok (String.trim (read output))
            | Unix.WEXITED 2 when read output = "" -> Error (String.trim (read errors))
            | _ -> failwith (Printf.sprintf "CBPV native case %d failed: %s" index (read errors))
          in
          if not (matches expected actual) then
            failwith (Printf.sprintf "CBPV native case %d disagrees with the semantic model" index)))
    cases;
  Printf.printf "%d CBPV evaluation-order and sanitized native comparisons passed\n"
    (List.length cases)
