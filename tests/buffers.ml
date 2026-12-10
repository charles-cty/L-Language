open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let cases =
  [
    ( "fn main() returns (r:I64[0]) do buffer b:I64 capacity 0 do return bufferValues(b) end end",
      Ok "[]",
      0 );
    ( "fn main() returns (r:Bool) do buffer b:I64 capacity 0 do return tryAppend(b,[]) end end",
      Ok "true",
      0 );
    ( "fn main() returns (r:(Nat,Nat)) do buffer b:I64 capacity 3 do return \
       (bufferLength(b),bufferCapacity(b)) end end",
      Ok "(0,3)",
      5 );
    ( "fn main() returns (r:I64[2]) do buffer b:I64 capacity 2 do assert tryAppend(b,[3,7]) return \
       bufferValues(b) end end",
      Ok "[3,7]",
      6 );
    ( "fn main() returns (r:I64[0]) do buffer b:I64 capacity 1 do assert not tryAppend(b,[3,7]) \
       return bufferValues(b) end end",
      Ok "[]",
      3 );
    ( "fn main() returns (r:I64[1]) do buffer b:I64 capacity 2 do assert tryAppend(b,[3]) assert \
       not tryAppend(b,[7,9]) return bufferValues(b) end end",
      Ok "[3]",
      6 );
    ( "fn main() returns (r:I64[3]) do buffer b:I64 capacity 3 do assert tryAppend(b,[3]) assert \
       tryAppend(b,[7,9]) return bufferValues(b) end end",
      Ok "[3,7,9]",
      9 );
    ( "fn main() returns (r:(I64[2],I64[3])) do buffer b:I64 capacity 2 do assert \
       tryAppend(b,[3,7]) let saved=bufferValues(b) bufferReserve(b,5) assert tryAppend(b,[9]) \
       return (saved,bufferValues(b)) end end",
      Ok "([3,7],[3,7,9])",
      20 );
    ( "fn main() returns (r:I64[2]) do buffer b:I64 capacity 1 do assert tryAppend(b,[3]) region \
       work do bufferReserve(b,5) assert tryAppend(b,[7]) end return bufferValues(b) end end",
      Ok "[3,7]",
      10 );
    ( "fn main() returns (r:I64[2]) do var result=[0,0] buffer b:I64 capacity 2 do assert \
       tryAppend(b,[3,7]) result:=bufferValues(b) end return result end",
      Ok "[3,7]",
      8 );
    ( "fn main() returns (r:I64[2]) do buffer outer:I64 capacity 2 do buffer inner:I64 capacity 2 \
       do assert tryAppend(inner,[3,7]) assert tryAppend(outer,bufferValues(inner)) end return \
       bufferValues(outer) end end",
      Ok "[3,7]",
      10 );
    ( "fn main() returns (r:I64[2]) do region work do buffer b:I64 capacity 2 do assert \
       tryAppend(b,[3,7]) return bufferValues(b) end end end",
      Ok "[3,7]",
      6 );
    ( "fn main() returns (r:Bool[2]) do buffer b:Bool capacity 3 do assert \
       tryAppend(b,[true,false]) return bufferValues(b) end end",
      Ok "[true,false]",
      7 );
    ( "fn main() returns (r:Nat) do buffer b:I64 capacity 4 do bufferReserve(b,2) return \
       bufferCapacity(b) end end",
      Ok "4",
      4 );
    ( "fn main() returns (r:Nat) do buffer b:I64 capacity 2 do return bufferLength(b) end end",
      Error "ResourceExhausted",
      1 );
    ( "fn main() returns (r:Nat) do buffer b:I64 capacity 2 do return bufferLength(b) end end",
      Ok "0",
      2 );
    ( "fn main() returns (r:Nat) do buffer b:I64 capacity 1 do assert tryAppend(b,[3]) \
       bufferReserve(b,10) return bufferLength(b) end end",
      Error "ResourceExhausted",
      11 );
    ( "fn main() returns (r:Nat) do buffer b:I64 capacity 1 do assert tryAppend(b,[3]) \
       bufferReserve(b,10) return bufferLength(b) end end",
      Ok "1",
      12 );
    ( "fn main() returns (r:I64) do buffer b:I64 capacity 1 do assert tryAppend(b,[3]) return \
       9223372036854775807+1 end end",
      Error "Overflow",
      2 );
  ]

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-buffer-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let native ?(sanitize = true) ?address_space admitted limits =
  with_file "" (fun executable ->
      with_file ".stdout" (fun output ->
          with_file ".stderr" (fun errors ->
              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize ~limits
                admitted ~entry:"main";
              let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let status =
                Fun.protect
                  ~finally:(fun () ->
                    Unix.close stdout;
                    Unix.close stderr)
                  (fun () ->
                    let command, arguments =
                      match address_space with
                      | None -> (executable, [| executable |])
                      | Some bytes ->
                          ( "prlimit",
                            [|
                              "prlimit"; Printf.sprintf "--as=%d:%d" bytes bytes; "--"; executable;
                            |] )
                    in
                    let pid = Unix.create_process command arguments Unix.stdin stdout stderr in
                    snd (Unix.waitpid [] pid))
              in
              match status with
              | Unix.WEXITED 0 when read errors = "" -> Ok (String.trim (read output))
              | Unix.WEXITED 2 when read output = "" -> Error (String.trim (read errors))
              | _ -> failwith ("native buffer failure: " ^ read errors))))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let () =
  List.iteri
    (fun index (text, expected, elements) ->
      let admitted = Elaborate.parse_and_check ~file:"buffer.l" text |> Prove.admit in
      let limits = { Interpret.steps = 100_000; elements } in
      let actual =
        match Interpret.run ~limits admitted ~entry:"main" [] with
        | Ok value -> Ok (Interpret.display value)
        | Error f -> Error f.message
      in
      let describe = function Ok v -> v | Error e -> e in
      ensure (matches expected actual)
        (Printf.sprintf "buffer interpreter case %d: %s" index (describe actual));
      let actual = native admitted limits in
      ensure (matches expected actual)
        (Printf.sprintf "buffer native case %d: %s" index (describe actual)))
    cases;
  List.iter
    (fun text ->
      try
        ignore (Elaborate.parse_and_check ~file:"buffer-rejected.l" text);
        failwith "expected buffer permission rejection"
      with Diagnostic.Error _ -> incr checks)
    [
      "fn main() returns (r:I64) do buffer b:I64 capacity 1 do return b end end";
      "fn main() do buffer b:I64 capacity 1 do let alias=b end end";
      "fn main() do buffer b:I64 capacity 1 do (b,b) end end";
      "fn main() returns (r:I64) do buffer b:I64 capacity 1 do return b[0] end end";
      "fn main() do buffer b:I64 capacity 1 do let f=fn(x:I64)=>bufferLength(b) end end";
      "fn main() do buffer b:I64 capacity 1 do tryAppend(b,[true]) end end";
      "fn main() do buffer b:String capacity 1 do () end end";
      "fn main() returns (r:Nat) do buffer b:I64 capacity 1 do () end return bufferLength(b) end";
      "fn main() do buffer b:I64 capacity 1 do tryAppend(if true then b else b end,[3]) end end";
    ];
  let collect =
    Elaborate.parse_and_check ~file:"buffer-model.l"
      "fn collect[n:Nat](values:I64[n],initial:Nat,extra:Nat) returns exists k:Nat.(r:I64[k]) do \
       buffer b:I64 capacity initial do var i:Nat=0 while i<n do let ok=tryAppend(b,[values[i]]) \
       if not ok then bufferReserve(b,bufferCapacity(b)+extra) let \
       accepted=tryAppend(b,[values[i]]) end i:=i+1 end return bufferValues(b) end end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x425546; 2026; 12; 10 |] in
  for sample = 0 to 499 do
    let length = Random.State.int random 21 in
    let initial = Random.State.int random 7 and extra = Random.State.int random 5 in
    let values = List.init length (fun _ -> Random.State.int random 41 - 20) in
    let capacity = ref initial and expected = ref [] in
    List.iter
      (fun value ->
        if List.length !expected = !capacity then capacity := !capacity + extra;
        if List.length !expected < !capacity then expected := !expected @ [ value ])
      values;
    let scalar n = Interpret.Num (Syntax.Nat, Z.of_int n) in
    let vector =
      Interpret.Vector
        (Array.of_list (List.map (fun n -> Interpret.Num (Syntax.I64, Z.of_int n)) values))
    in
    let expected =
      Interpret.Vector
        (Array.of_list (List.map (fun n -> Interpret.Num (Syntax.I64, Z.of_int n)) !expected))
    in
    match Interpret.run collect ~entry:"collect" [ vector; scalar initial; scalar extra ] with
    | Ok value -> ensure (Interpret.equal value expected) (Printf.sprintf "buffer model %d" sample)
    | Error f -> failwith f.message
  done;
  let reclamation =
    Elaborate.parse_and_check ~file:"buffer-reclamation.l"
      "fn main() returns (r:Nat) do var i:Nat=0 var count:Nat=0 while i<128 do buffer \
       iteration:I64 capacity 20000 do count:=count+bufferCapacity(iteration) end i:=i+1 end \
       return count end"
    |> Prove.admit
  in
  ensure
    (native ~sanitize:false ~address_space:67_108_864 reclamation
       { Interpret.steps = 5_000_000; elements = 2_560_000 }
    = Ok "2560000")
    "buffer scope must release native capacity under a 64 MiB address-space limit";
  Printf.printf
    "%d scoped-buffer, capacity-boundary, initialized-prefix, and native cleanup checks passed\n"
    !checks
