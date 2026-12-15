open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let cases =
  [
    ( "fun main() => (r:Array[Nat,2,1]) do let x:Array[I64,2,3]=reshape([2,3],[1,3,9,2,5,10]) return \
       rank(shape,1)(x) end",
      Ok "reshape([2,1],[3,3])",
      100 );
    ( "fun main() => (r:Array[I64,2,3]) do return rank(sort,1)(reshape([2,3],[9,1,3,10,5,2])) end",
      Ok "reshape([2,3],[1,3,9,2,5,10])",
      100 );
    ( "fun main() => (r:Array[Nat,2]) do let x:Array[I64,2,3]=reshape([2,3],[1,3,9,2,5,10]) return \
       rank(rankOf,1)(x) end",
      Ok "[1,1]",
      100 );
    ( "fun main() => (r:Array[I64,2,0,3]) do return rank(fun(x:I64)=>[1,2,3],0)(reshape([2,0],[])) end",
      Ok "reshape([2,0,3],[])",
      100 );
    ("fun main() => (r:Array[I64,0]) do return rank(minimum,1)(reshape([0,0],[])) end", Ok "[]", 100);
    ( "fun main() => (r:Array[I64,1]) do return rank(minimum,1)(reshape([1,0],[])) end",
      Error "DomainError: empty extremum",
      100 );
    ( "fun main() => (r:Array[Nat,4611686018427387903,2]) do return \
       rank(size,1)(reshape([4611686018427387903,2,0],[])) end",
      Error "ResourceExhausted",
      100 );
    ( "fun main() => (r:Array[I64,2]) do return rank(sum,1)(reshape([2,0],[])) end",
      Error "ResourceExhausted",
      3 );
    ("fun main() => (r:Array[I64,2]) do return rank(sum,1)(reshape([2,0],[])) end", Ok "[0,0]", 4);
    ("fun main() => (r:I64) do return rank(fun(x:I64)=>10/x,0)(0) end", Error "DivisionByZero", 0);
    ( "fun main() => (r:Array[I64,2,3]) do region work do return \
       rank(reverse,1)(reshape([2,3],[1,3,9,2,5,10])) end end",
      Ok "reshape([2,3],[9,3,1,10,5,2])",
      100 );
    ( "fun main() => (r:Array[I64,2]) do return rank(sum,1)(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "[13,17]",
      100 );
    ("fun main() => (r:Array[I64,3]) do return rank(sub,(0,0))([9,7,5],1) end", Ok "[8,6,4]", 100);
    ("fun main() => (r:Array[I64,3]) do return rank(sub,(0,0))(20,[9,7,5]) end", Ok "[11,13,15]", 100);
    ( "fun main() => (r:Array[I64,3]) do return rank(sub,(0,0))([9,7,5],[1,2,3]) end",
      Ok "[8,5,2]",
      100 );
    ("fun main() => (r:I64) do return rank(sub,(0,0))(7,3) end", Ok "4", 0);
    ("fun main() => (r:I64) do return rank(fun(x:I64)=>x+1,0)(reshape([],[3])) end", Ok "4", 100);
    ( "fun main() => (r:Array[I64,2,3]) do return \
       rank(fun(row:Array[I64,3])=>row+1,1)(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "reshape([2,3],[2,4,10,3,6,11])",
      100 );
    ( "fun main() => (r:Array[I64,2,3]) do return rank(reverse,1)(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "reshape([2,3],[9,3,1,10,5,2])",
      100 );
    ( "fun main() => (r:Array[I64,2,3,2]) do return \
       rank(transpose,2)(reshape([2,2,3],[1,2,3,4,5,6,7,8,9,10,11,12])) end",
      Ok "reshape([2,3,2],[1,4,2,5,3,6,7,10,8,11,9,12])",
      100 );
    ("fun main() => (r:Array[I64,2]) do return rank(sum,1)(reshape([2,0],[])) end", Ok "[0,0]", 100);
    ( "fun main() => (r:Array[I64,0]) do return rank(fun(row:Array[I64,3])=>1/0,1)(reshape([0,3],[])) end",
      Ok "[]",
      100 );
    ( "fun main() => (r:Array[I64,0,3]) do return rank(fun(x:I64)=>[1,2,3],0)([]) end",
      Ok "reshape([0,3],[])",
      0 );
    ( "fun main() => (r:Array[I64,0,3]) do return rank(reverse,1)(reshape([0,3],[])) end",
      Ok "reshape([0,3],[])",
      100 );
    ( "fun main() => (r:Array[I64,2,0]) do return rank(reverse,1)(reshape([2,0],[])) end",
      Ok "reshape([2,0],[])",
      100 );
    ( "fun main() => (r:Array[I64,2]) do return rank(fun(x:I64)=>reshape([],[x]),0)([3,7]) end",
      Error "ResourceExhausted",
      7 );
    ( "fun main() => (r:Array[I64,2]) do return rank(fun(x:I64)=>reshape([],[x]),0)([3,7]) end",
      Ok "[3,7]",
      8 );
    ( "fun main() => (r:Array[Nat,3,2]) do let n:Nat=2 return rank(fun(x:Nat)=>iota(n),0)([1,2,3]) end",
      Ok "reshape([3,2],[0,1,0,1,0,1])",
      100 );
    ( "fun main() => (r:Array[String,2]) do return rank(fun(x:I64)=>if x>0 then \"yes\" else \"no\" \
       end,0)([1,-1]) end",
      Ok "[\"yes\",\"no\"]",
      100 );
    ( "fun main() => (r:Array[String,2,2]) do return rank(fun(x:I64)=>[\"a\",\"b\"],0)([1,2]) end",
      Ok "reshape([2,2],[\"a\",\"b\",\"a\",\"b\"])",
      100 );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       rank(fun(row:Array[I64,3])=>rank(fun(x:I64)=>x+1,0)(row),1)(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "reshape([2,3],[2,4,10,3,6,11])",
      100 );
    ( "fun difference(row:Array[I64,3]) => (r:I64) do return row[2]-row[0] end fun main() => \
       (r:Array[I64,2]) do return rank(difference,1)(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "[8,8]",
      100 );
    ( "fun identity[n:Nat](x:Array[I64,n]) => (r:Array[I64,n]) do return x end fun main() => \
       (r:Array[I64,2,3]) do return rank(identity,1)(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "reshape([2,3],[1,3,9,2,5,10])",
      100 );
    ( "fun sum(row:Array[I64,3]) => (r:I64) do return row[0] end fun main() => (r:Array[I64,2]) do \
       return rank(sum,1)(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "[1,2]",
      100 );
    ( "fun main() => (r:Array[Bool,2]) do return rank(eq,(0,0))([1,2],[2,2]) end",
      Ok "[false,true]",
      100 );
    ( "fun main() => (r:Array[I64,2]) do return \
       rank(fun(row:Array[I64,3],v:I64)=>sum(row)-v,(1,0))(reshape([2,3],[1,3,9,2,5,10]),[2,3]) end",
      Ok "[11,14]",
      100 );
    ( "fun main() => (r:Array[I64,2]) do return \
       rank(fun(row:Array[I64,3],v:I64)=>sum(row)-v,(1,0))(reshape([2,3],[1,3,9,2,5,10]),2) end",
      Ok "[11,15]",
      100 );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       rank(add,(1,1))(reshape([2,3],[1,3,9,2,5,10]),[1,2,3]) end",
      Ok "reshape([2,3],[2,5,12,3,7,13])",
      100 );
    ( "fun main() => (r:Array[I64,2]) do return \
       rank(fun(x:I64,y:I64,z:I64)=>x-y*z,(0,0,0))([9,7],[2,3],2) end",
      Ok "[5,1]",
      100 );
    ( "fun main() => (r:Array[I64,2]) do let n:Nat=2 let m:Nat=3 let x:Array[I64,n]=[1,2] let \
       y:Array[I64,m]=[1,2,3] return rank(sub,(0,0))(x,y) end",
      Error "ShapeMismatch",
      100 );
    ( "fun main() => (r:Array[I64,0]) do let n:Nat=3 let x:Array[I64,0,n]=reshape([0,3],[]) return \
       rank(fun(row:Array[I64,2])=>1/0,1)(x) end",
      Error "ShapeMismatch",
      100 );
    ( "fun main() => (r:Array[I64,2,2]) do return rank(fun(x:I64)=>if x>0 then [x,x] else \
       compress([true,false],[x,x]) end,0)([1,-1]) end",
      Error "ShapeMismatch",
      100 );
    ( "fun main() => (r:Array[I64,2]) do return rank(fun(x:I64)=>10/x,0)([2,0]) end",
      Error "DivisionByZero",
      100 );
    ( "fun main() => (r:Array[I64,1]) do return rank(sum,1)(reshape([1,2],[9223372036854775807,1])) \
       end",
      Error "Overflow",
      100 );
    ( "fun main() => (r:Array[Nat,2]) do return \
       rank(fun(row:Bytes)=>size(row),1)(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "[3,3]",
      100 );
  ]

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-rank-" suffix in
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
              | _ -> failwith ("native rank failure: " ^ read errors))))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let () =
  List.iteri
    (fun index (text, expected, elements) ->
      let program =
        try Elaborate.parse_and_check ~file:"rank.l" text
        with Diagnostic.Error (at, message) ->
          failwith (Printf.sprintf "rank case %d: %s" index (Diagnostic.render (at, message)))
      in
      let admitted = Prove.admit program in
      let limits = { Interpret.steps = 100_000; elements } in
      let actual =
        match Interpret.run ~limits admitted ~entry:"main" [] with
        | Ok value -> Ok (Interpret.display value)
        | Error f -> Error f.message
      in
      let describe = function Ok v -> v | Error e -> e in
      ensure (matches expected actual)
        (Printf.sprintf "rank interpreter case %d: %s" index (describe actual));
      let actual = native admitted limits in
      ensure (matches expected actual)
        (Printf.sprintf "rank native case %d: %s" index (describe actual)))
    cases;
  List.iter
    (fun text ->
      try
        ignore (Elaborate.parse_and_check ~file:"rank-rejected.l" text);
        failwith "expected static rank rejection"
      with Diagnostic.Error _ -> incr checks)
    [
      "fun main() => (r:Array[I64,2]) do return rank(sum,2)([1,2]) end";
      "fun main() => (r:Array[I64,2]) do return rank(add,(0,0))([1,2]) end";
      "fun main() => (r:Array[I64,2]) do return rank(fun(x:I64)=>x,-1)([1,2]) end";
      "fun main() => (r:Array[I64,2]) do let r:Nat=0 return rank(fun(x:I64)=>x,r)([1,2]) end";
      "fun main() => (r:Array[Nat,2,2]) do return rank(fun(x:Nat)=>iota(x),0)([1,2]) end";
      "fun main() => (r:Array[I64,2,2]) do return \
       rank(fun(x:I64)=>compress([true,false],[x,x]),0)([1,2]) end";
      "fun main() => (r:Array[I64,2]) do return rank(sub,(0,0))([1,2],[1,2,3]) end";
      "fun main() => (r:Array[I64,2]) do var captured:I64=1 return \
       rank(fun(x:I64)=>captured+x,0)([1,2]) end";
      "fun external(x:I64) => (r:I64) effects {files} do perform files.write(\"output\",[1]) \
       return x end fun main() => (r:Array[I64,2]) effects {files} do return rank(external,0)([1,2]) \
       end";
      "fun main() => (r:Array[I64,2]) do return rank(fun(x:I64)=>Ok(x),0)([1,2]) end";
    ];
  let reclamation =
    Elaborate.parse_and_check ~file:"rank-reclamation.l"
      "fun main() => (r:Array[Nat,128]) do return rank(fun(x:Nat)=>size(iota(20000)),0)(iota(128)) end"
    |> Prove.admit
  in
  let expected =
    Interpret.Vector (Array.make 128 (Interpret.Num (Syntax.Nat, Z.of_int 20000)))
    |> Interpret.display
  in
  ensure
    (native ~sanitize:false ~address_space:67_108_864 reclamation
       { Interpret.steps = 5_000_000; elements = 2_560_256 }
    = Ok expected)
    "rank cell scratch must be reclaimed under a 64 MiB address-space limit";
  let models =
    Elaborate.parse_and_check ~file:"rank-models.l"
      "fun rows[m:Nat,n:Nat](a:Array[I64,m,n]) => (r:Array[I64,m]) do return rank(sum,1)(a) end fun \
       reversed[m:Nat,n:Nat](a:Array[I64,m,n]) => (r:Array[I64,m,n]) do return rank(reverse,1)(a) end fun \
       subtract[m:Nat,n:Nat](a:Array[I64,m,n],b:Array[I64,n]) => (r:Array[I64,m,n]) do return \
       rank(sub,(1,1))(a,b) end fun nested[m:Nat,n:Nat](a:Array[I64,m,n]) => (r:I64) do return \
       rank(fun(cell:Array[I64,m,n])=>sum(rank(sum,1)(cell)),2)(a) end fun \
       difference[n:Nat](a:Array[I64,n],b:Array[I64,n]) => (r:Array[I64,n]) do return rank(sub,(0,0))(a,b) end \
       fun transposed[a:Nat,b:Nat,c:Nat](x:Array[I64,a,b,c]) => (r:Array[I64,a,c,b]) do return \
       rank(transpose,2)(x) end"
    |> Prove.admit
  in
  let identity =
    Elaborate.parse_and_check ~file:"rank-identity.l"
      "fun identity[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m,n]) ensures r==x ensures \
       r==rank(fun(row:Array[I64,n])=>row,1)(x) do return rank(fun(value:I64)=>value,0)(x) end"
  in
  ensure (Prove.success (Prove.run identity)) "rank identity value laws and matching cell domains";
  let guarded =
    Elaborate.parse_and_check ~file:"rank-identity-domain.l"
      "fun identity[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m,n]) ensures \
       r==rank(fun(row:Array[I64,2])=>row,1)(x) do return x end"
  in
  ensure (not (Prove.success (Prove.run guarded))) "rank identity erased a callback shape guard";
  let established =
    Elaborate.parse_and_check ~file:"rank-identity-domain-established.l"
      "fun identity[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m,n]) requires n==2 ensures \
       r==rank(fun(row:Array[I64,2])=>row,1)(x) do return x end"
  in
  ensure
    (Prove.success (Prove.run established))
    "rank cell shape can use established outer dimensions";
  (try
     ignore
       (Elaborate.parse_and_check ~file:"rank-zero-proof.l"
          "fun identity(x:Array[I64]) => (r:Array[I64]) ensures r==rank(fun(value:I64)=>value,0)(x) do \
           return x end");
     failwith "rank-zero array identity became a scalar equality"
   with Diagnostic.Error _ -> incr checks);
  let integer n = Interpret.Num (Syntax.I64, Z.of_int n) in
  let vector values = Interpret.Vector (Array.of_list (List.map integer values)) in
  let verify entry arguments expected =
    match Interpret.run models ~entry arguments with
    | Ok actual -> ensure (Interpret.equal actual expected) ("independent rank model: " ^ entry)
    | Error failure -> failwith failure.message
  in
  let random = Random.State.make [| 0x52414e4b; 2026; 12; 10 |] in
  for rows = 0 to 5 do
    for columns = 0 to 5 do
      let values = Array.init (rows * columns) (fun _ -> Random.State.int random 101 - 50) in
      let matrix = Interpret.Matrix ([ rows; columns ], Array.map integer values) in
      let sums =
        Array.init rows (fun row ->
            let total = ref 0 in
            for column = 0 to columns - 1 do
              total := !total + values.((row * columns) + column)
            done;
            integer !total)
      in
      verify "rows" [ matrix ] (Interpret.Vector sums);
      let reversed = Array.make (rows * columns) (integer 0) in
      for row = 0 to rows - 1 do
        for column = 0 to columns - 1 do
          reversed.((row * columns) + column) <-
            integer values.((row * columns) + (columns - 1 - column))
        done
      done;
      verify "reversed" [ matrix ] (Interpret.Matrix ([ rows; columns ], reversed));
      let right = List.init columns (fun _ -> Random.State.int random 31 - 15) in
      let expected =
        Array.init (rows * columns) (fun i -> integer (values.(i) - List.nth right (i mod columns)))
      in
      verify "subtract" [ matrix; vector right ] (Interpret.Matrix ([ rows; columns ], expected));
      verify "nested" [ matrix ] (integer (Array.fold_left ( + ) 0 values))
    done
  done;
  for _sample = 0 to 399 do
    let length = Random.State.int random 25 in
    let left = List.init length (fun _ -> Random.State.int random 201 - 100) in
    let right = List.init length (fun _ -> Random.State.int random 201 - 100) in
    verify "difference" [ vector left; vector right ] (vector (List.map2 ( - ) left right))
  done;
  for frames = 0 to 3 do
    for rows = 0 to 3 do
      for columns = 0 to 3 do
        let values = Array.init (frames * rows * columns) (fun i -> integer ((i * 3) - 7)) in
        let expected = Array.make (Array.length values) (integer 0) in
        for frame = 0 to frames - 1 do
          for row = 0 to rows - 1 do
            for column = 0 to columns - 1 do
              expected.((frame * rows * columns) + (column * rows) + row) <-
                values.((frame * rows * columns) + (row * columns) + column)
            done
          done
        done;
        verify "transposed"
          [ Interpret.Matrix ([ frames; rows; columns ], values) ]
          (Interpret.Matrix ([ frames; columns; rows ], expected))
      done
    done
  done;
  let higher_order =
    Elaborate.parse_and_check ~file:"rank-function-value.l"
      "fun transform(f:fn(I64) -> I64,x:Array[I64,3]) => (r:Array[I64,3]) do return rank(f,0)(x) end fun main() \
       => (r:Array[I64,3]) do let offset:I64=7 let f=fun(x:I64)=>offset-x return \
       transform(f,[1,3,9]) end"
    |> Prove.admit
  in
  (match Interpret.run higher_order ~entry:"main" [] with
  | Ok value -> ensure (Interpret.display value = "[6,4,-2]") "rank pure function values"
  | Error failure -> failwith failure.message);
  Printf.printf "%d rank cell/frame, uniform-result, native lifetime, and cleanup checks passed\n"
    !checks
