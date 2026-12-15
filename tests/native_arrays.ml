open L_language

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let cases =
  [
    ( "fun select() => (r:Array[I64,2,3]) do region local do let xs:Array[I64,3]=[5,17,31] return \
       xs[reshape([2,3],[2,0,2,1,1,0])] end end fun main() => (r:Array[I64,2,3]) do return select() \
       end",
      Ok "reshape([2,3],[31,5,31,17,17,5])" );
    ( "fun main() => (r:Array[I64,2,0]) do let xs:Array[I64,0]=[] let ids:Array[Nat,2,0]=reshape([2,0],[]) \
       return xs[ids] end",
      Ok "reshape([2,0],[])" );
    ( "fun main() => (r:Array[I64]) do let xs:Array[I64,2]=[7,11] return xs[reshape([],[1])] end",
      Ok "reshape([],[11])" );
    ( "fun main() => (r:Array[I64,1,2]) do let xs:Array[I64,2]=[7,11] return xs[reshape([1,2],[1,2])] end",
      Error "BoundsError" );
    ( "fun main() => (r:Array[I64,1,2]) do let xs:Array[I64,2]=[7,11] let \
       ids:Array[I64,1,2]=reshape([1,2],[0,-1]) return xs[ids] end",
      Error "BoundsError" );
    ( "fun main() => (r:Bool) ensures r do let x:Array[I64,2]=[3,7] let a=map(fun(v:I64)=>true,x) \
       return a[[0]]==a[[0,1]] end",
      Ok "false" );
    ( "fun rows[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m]) do return rank(sum,1)(x) end fun main() \
       => (r:Array[I64,2]) do return rows(reshape([2,3],[2,-1,4,0,3,-3])) end",
      Ok "[5,0]" );
    ( "fun main() => (r:Array[I64,0,3]) do return transpose(reshape([3,0],[])) end",
      Ok "reshape([0,3],[])" );
    ("fun main() => (r:Array[I64]) do return transpose(reshape([],[7])) end", Ok "reshape([],[7])");
    ( "fun identity(x:Array[I64,2,3,1]) => (r:Array[I64,2,3,1]) do return transpose(transpose(x)) end fun \
       main() => (r:Array[I64,2,3,1]) do return identity(reshape([2,3,1],[1,2,3,4,5,6])) end",
      Ok "reshape([2,3,1],[1,2,3,4,5,6])" );
    ( "fun main() => (r:Array[Bool,2,2]) do return boolNot(reshape([2,2],[1,-1,0,3])>0) end",
      Ok "reshape([2,2],[false,true,true,false])" );
    ("fun main() => (r:Array[I64,2]) do return rank(sum,1)(reshape([2,0],[])) end", Ok "[0,0]");
    ("fun main() => (r:Array[I64,3]) do return sums([2,-4,5]) end", Ok "[2,-2,3]");
    ("fun main() => (r:Array[I64,2,2]) do return reshape([2,2],[1,2,3]) end", Error "ShapeMismatch");
    ( "fun main() => (r:I64) do let a:Array[I64,2,2]=reshape([2,2],[1,2,3,4]) return a[0,2] end",
      Error "BoundsError" );
    ( "fun main() => (r:I64) do let a:Array[I64,2,2]=reshape([2,2],[1,2,3,4]) return a[2,0] end",
      Error "BoundsError" );
    ( "fun main() => (r:Array[I64,0,2]) do let m:Nat=0 let n:Nat=2 let a:Array[I64,m,n]=reshape([0,2],[]) \
       let b:Array[I64,n,m]=reshape([2,0],[]) return a+b end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Array[I64,1]) do return rank(sum,1)(reshape([1,2],[9223372036854775807,1])) \
       end",
      Error "Overflow" );
    ("fun main() => (r:Array[I64,3]) do return sums([9223372036854775807,1,-1]) end", Error "Overflow");
    ( "fun main() => (r:Array[I64,0,4611686018427387903,4611686018427387903]) do return \
       reshape([0,4611686018427387903,4611686018427387903],[]) end",
      Ok "reshape([0,4611686018427387903,4611686018427387903],[])" );
    ( "fun main() => (r:Array[I64,4611686018427387903,4611686018427387903]) do return \
       reshape([4611686018427387903,4611686018427387903],[]) end",
      Error "ShapeMismatch" );
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program = Elaborate.parse_and_check ~file:"native_arrays.l" source in
      let admitted = Prove.admit program in
      let interpreted =
        match Interpret.run admitted ~entry:"main" [] with
        | Ok value -> Ok (Interpret.display value)
        | Error failure -> Error failure.message
      in
      if interpreted <> expected then
        failwith
          (Printf.sprintf "interpreter case %d disagrees with the independent expected result" index);
      let executable = Temp.file "l-native-array-" "" in
      let output = Temp.file "l-native-array-" ".stdout" in
      let errors = Temp.file "l-native-array-" ".stderr" in
      Fun.protect
        ~finally:(fun () -> List.iter Sys.remove [ executable; output; errors ])
        (fun () ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true admitted
            ~entry:"main";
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
            | _ -> failwith (Printf.sprintf "native case %d failed: %s" index (read errors))
          in
          if actual <> expected then
            failwith
              (Printf.sprintf "native case %d disagrees: %s %s" index (read output) (read errors))))
    cases;
  Printf.printf "%d sanitized native array comparisons passed\n" (List.length cases)
