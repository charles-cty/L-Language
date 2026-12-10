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

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-generic-record-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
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
          (status, read output, read errors)))

let checked source = Elaborate.parse_and_check ~file:"generic-records.l" source

let interpreted ?(limits = Interpret.default_limits) program =
  match Interpret.run ~limits program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let native ?(limits = Interpret.default_limits) program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true ~limits
        program ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, output, "" -> Ok (String.trim output)
      | Unix.WEXITED 2, "", errors -> Error (String.trim errors)
      | _, output, errors -> failwith ("native generic record: " ^ output ^ errors))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok value -> value | Error failure -> failure

let cases =
  [
    ( "record Box[A] do value:A end fn consume[n:Nat](xs:Nat[n],b:Box[() -> Nat[n]]) returns \
       (r:Nat) do return size(b.value()) end fn main() returns (r:Nat) do return \
       consume([3,7],Box{value=fn()=>iota(2)}) end",
      Ok "2" );
    ( "record Box[A] do value:A end fn consume[n:Nat](xs:Nat[n],b:Box[() -> Nat[n]]) returns \
       (r:Nat) do return size(b.value()) end fn main() returns (r:Nat) do return \
       consume([3,7],Box{value=fn()=>iota(3)}) end",
      Error "ShapeMismatch" );
    ( "record Box[A] do value:A end fn count[n:Nat](b:Box[Nat[n]]) returns (r:Nat) do return n end \
       fn main() returns (r:Nat) do return count(Box{value=[3,7,11]}) end",
      Ok "3" );
    ( "record Marker[A] do end fn make[n:Nat](x:Nat[n]) returns (r:Marker[Nat[n]] -> I64) do \
       return fn(m:Marker[Nat[n]])=>7 end fn main() returns (r:I64) do let \
       mark:Marker[Nat[2]]=Marker{} return make([3,7])(mark) end",
      Ok "7" );
    ( "record Box[A] do value:A end record Wrapper[A] do inner:Box[A] end fn main() returns \
       (r:Wrapper[Nat]) do return Wrapper{inner=Box{value=7}} end",
      Ok "Wrapper{inner=Box{value=7}}" );
    ( "record Marker[A] do tag:I64 end fn make[n:Nat](x:Nat[n]) returns (r:Nat -> Marker[Nat[n]]) \
       do return fn(i:Nat)=>Marker{tag=7} end fn main() returns (r:Marker[Nat[2]]) do return \
       make([3,7])(0) end",
      Ok "Marker{tag=7}" );
    ( "record Marker[A] do end fn main() returns (r:Marker[Marker[I64]]) do return Marker{} end",
      Ok "Marker{}" );
    ( "record Matrix[A,m:Nat,n:Nat] do data:Array[A,m,n] end fn main() returns (r:Matrix[Nat,0,3]) \
       do return Matrix{data=reshape([0,3],[])} end",
      Ok "Matrix{data=reshape([0,3],[])}" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[I64]) do return Box{value=7} end",
      Ok "Box{value=7}" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[Nat]) do return Box{value=7} end",
      Ok "Box{value=7}" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[String]) do return Box{value=\"L\"} end",
      Ok "Box{value=\"L\"}" );
    ( "record Marker[A] do end fn main() returns (r:Marker[I64]) do return Marker{} end",
      Ok "Marker{}" );
    ( "record Pair[A,B] do first:A,second:B end fn main() returns (r:Pair[I64,Nat]) do return \
       Pair{second=7,first=3} end",
      Ok "Pair{first=3,second=7}" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[Box[I64]]) do return \
       Box{value=Box{value=7}} end",
      Ok "Box{value=Box{value=7}}" );
    ( "record Box[A] do value:A end type Option[A] = None | Some(A) fn main() returns \
       (r:Box[Option[Nat]]) do return Box{value=Some(7)} end",
      Ok "Box{value=Some(7)}" );
    ( "record Box[A] do value:A end type Option[A] = None | Some(A) fn main() returns \
       (r:Option[Box[Nat]]) do return Some(Box{value=7}) end",
      Ok "Some(Box{value=7})" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[(Nat,String)]) do return \
       Box{value=(7,\"L\")} end",
      Ok "Box{value=(7,\"L\")}" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[Result[Nat,String]]) do return \
       Box{value=Ok(7)} end",
      Ok "Box{value=Ok(7)}" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[Nat[2]]) do return Box{value=[3,7]} end",
      Ok "Box{value=[3,7]}" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[Nat[0,3]]) do return \
       Box{value=reshape([0,3],[])} end",
      Ok "Box{value=reshape([0,3],[])}" );
    ( "record Block[A,n:Nat] do data:Array[A,n] end fn main() returns (r:Block[Nat,2]) do return \
       Block{data=[3,7]} end",
      Ok "Block{data=[3,7]}" );
    ( "record Block[A,n:Nat] do data:Array[A,n] end fn main() returns (r:Block[Nat,0]) do return \
       Block{data=[]} end",
      Ok "Block{data=[]}" );
    ( "record Block[A,n:Nat] do data:Array[A,n] end record Box[A] do value:A end fn main() returns \
       (r:Block[Box[I64],2]) do return Block{data=[Box{value=3},Box{value=7}]} end",
      Ok "Block{data=[Box{value=3},Box{value=7}]}" );
    ( "record Block[A,n:Nat] do data:Array[A,n] end record Wrapper[A,n:Nat] do child:Block[A,n] \
       end fn count[n:Nat](w:Wrapper[Nat,n]) returns (r:Nat) do return n end fn main() returns \
       (r:Nat) do return count(Wrapper{child=Block{data=[3,7,11]}}) end",
      Ok "3" );
    ( "record Block[A,n:Nat] do data:Array[A,n] end fn copy[n:Nat](b:Block[Nat,n]) returns \
       (r:Block[Nat,n]) do return b end fn main() returns (r:Block[Nat,2]) do return \
       copy(Block{data=[3,7]}) end",
      Ok "Block{data=[3,7]}" );
    ( "record Box[A] do value:A end fn main() returns (r:Array[Box[Nat],2]) do return \
       [Box{value=3},Box{value=7}] end",
      Ok "[Box{value=3},Box{value=7}]" );
    ( "record Box[A] do value:A end fn main() returns (r:Array[Box[I64],2]) do return \
       map(fn(x:I64)=>Box{value=x},[3,7]) end",
      Ok "[Box{value=3},Box{value=7}]" );
    ( "record Box[A] do value:A end fn main() returns (r:I64[2]) do let \
       boxes:Array[Box[I64],2]=[Box{value=3},Box{value=7}] return \
       rank(fn(b:Box[I64])=>b.value,0)(boxes) end",
      Ok "[3,7]" );
    ( "record Box[A] do value:A end fn main() returns (r:Array[Box[Nat],2]) do return \
       tabulate([2],fn(i:Nat)=>Box{value=i}) end",
      Ok "[Box{value=0},Box{value=1}]" );
    ( "record Box[A] do value:A end fn make() returns (r:Box[Nat[2]]) do region local do return \
       Box{value=[3,7]} end end fn main() returns (r:Nat) do return make().value[1] end",
      Ok "7" );
    ( "record Box[A] do value:A end fn make() returns (r:Box[Nat -> I64]) do region local do let \
       xs=[3,7] return Box{value=fn(i:Nat)=>xs[i]} end end fn main() returns (r:I64) do return \
       make().value(1) end",
      Ok "7" );
    ( "record Box[A] do value:A end fn make() returns (r:Nat -> Box[Nat[2]]) do region local do \
       let b:Box[Nat[2]]=Box{value=[3,7]} return fn(i:Nat)=>b end end fn main() returns (r:Nat) do \
       return make()(0).value[1] end",
      Ok "7" );
    ( "record Block[A,n:Nat] do data:Array[A,n] end fn make[n:Nat](x:Nat[n]) returns \
       (r:Block[Nat,n] -> I64) do return fn(b:Block[Nat,n])=>7 end fn use(f:Block[Nat,2] -> I64) \
       returns (r:I64) do return f(Block{data=[3,7]}) end fn main() returns (r:I64) do return \
       use(make(compress([true,true],[3,7]))) end",
      Ok "7" );
    ( "record Box[A] do value:A end fn make[n:Nat](x:Nat[n]) returns (r:Box[Nat[n]] -> I64) do \
       return fn(b:Box[Nat[n]])=>7 end fn use(f:Box[Bytes] -> I64) returns (r:I64) do return \
       f(Box{value=[3,7]}) end fn main() returns (r:I64) do return use(make([3,7,11])) end",
      Error "ShapeMismatch" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[Nat[2]]) do return \
       Box{value=compress([true,false],[3,7])} end",
      Error "ShapeMismatch" );
    ( "record Pair[A] do first:A,second:A end fn main() returns (r:Pair[Nat[2]]) do return \
       Pair{first=[3,7],second=compress([true,false],[11,13])} end",
      Error "ShapeMismatch" );
    ( "record Box[A] do value:A end fn main() returns (r:Box[Nat]) do var b:Box[Nat]=Box{value=3} \
       let saved=b region local do b:=Box{value=7} end return saved end",
      Ok "Box{value=3}" );
    ( "record Pair[A] do first:A,second:A end fn main() returns (r:Pair[I64]) do return \
       Pair{second=1/0,first=9223372036854775807+1} end",
      Error "DivisionByZero" );
    ( "record Box[A] do value:A end fn main() returns (r:Bool) do let a:Box[Nat]=Box{value=3} let \
       b:Box[Nat]=Box{value=7} return a==b end",
      Ok "false" );
  ]

let rejected =
  [
    "record Marker[A] do end fn main() returns (r:Array[Marker[Nat],1]) do let \
     a:Marker[I64]=Marker{} return [a] end";
    "record Block[A,n:Nat] do data:Array[A,n] end fn main() returns (r:Block[I64,2]) do let \
     a:Block[Nat,2]=Block{data=[3,7]} return a end";
    "record Box[A] do value:A end fn main() returns (r:Box) do return Box{value=7} end";
    "record Box[A] do value:A end fn main() returns (r:Box[3]) do return Box{value=7} end";
    "record Box[A] do value:A end fn main() returns (r:Box[I64,Nat]) do return Box{value=7} end";
    "record Box[A] do value:A end fn main() returns (r:Box[Nat]) do return Box{value=true} end";
    "record Marker[A] do end fn use(x:Marker[Nat]) returns (r:Unit) do return () end fn main() \
     returns (r:Unit) do let x:Marker[I64]=Marker{} return use(x) end";
    "record Marker[A] do end fn main() returns (r:Bool) do let a:Marker[I64]=Marker{} let \
     b:Marker[Nat]=Marker{} return a==b end";
    "record Box[A] do value:A end fn main() returns (r:Unit) do let b=Box{value=7} return () end";
    "record Block[A,n:Nat] do data:Array[A,n] end fn main() returns (r:Block[Nat,Nat]) do return \
     Block{data=[3,7]} end";
    "record Block[n:Nat,A] do data:Array[A,n] end fn main() returns (r:Unit) do return () end";
    "record Box[A,A] do value:A end fn main() returns (r:Unit) do return () end";
    "record Block[A,A:Nat] do value:A end fn main() returns (r:Unit) do return () end";
    "record Box[Nat] do value:Nat end fn main() returns (r:Unit) do return () end";
    "record Box[A] do value:B end fn main() returns (r:Unit) do return () end";
    "record Box[A] do value:Box[A] end fn main() returns (r:Unit) do return () end";
    "record Box[A] do value:Array[Box[A],0] end fn main() returns (r:Unit) do return () end";
    "record Box[A] do value:Other[A] end record Other[B] do value:Box[B] end fn main() returns \
     (r:Unit) do return () end";
    "record Box[A] do value:A end fn main() returns (r:Bool) do let b:Box[Nat -> \
     I64]=Box{value=fn(i:Nat)=>7} return b==b end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith
            (Printf.sprintf "generic record case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual = interpreted program in
      ensure (matches expected actual)
        (Printf.sprintf "generic record interpreter %d: %s" index (describe actual));
      let actual = native program in
      ensure (matches expected actual)
        (Printf.sprintf "generic record native %d: %s" index (describe actual)))
    cases;
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "generic record rejection %d" index))
    rejected;
  let budget =
    checked
      "record Box[A] do value:A end fn main() returns (r:Box[Nat[2]]) do return Box{value=[3,7]} \
       end"
    |> Prove.admit
  in
  for elements = 0 to 4 do
    let limits = { Interpret.default_limits with elements } in
    let expected = if elements < 3 then Error "ResourceExhausted" else Ok "Box{value=[3,7]}" in
    ensure
      (matches expected (interpreted ~limits budget))
      "generic record interpreter allocation boundary";
    ensure (matches expected (native ~limits budget)) "generic record native allocation boundary"
  done;
  let empty =
    checked "record Marker[A] do end fn main() returns (r:Marker[Nat]) do return Marker{} end"
    |> Prove.admit
  in
  let zero = { Interpret.default_limits with elements = 0 } in
  ensure
    (matches (Ok "Marker{}") (interpreted ~limits:zero empty))
    "phantom type interpreter allocated a field";
  ensure
    (matches (Ok "Marker{}") (native ~limits:zero empty))
    "phantom type native allocated a field";
  let proof =
    checked
      "record Box[A] do value:A end fn copy(x:Box[I64]) returns (r:Box[I64]) ensures \
       r.value==x.value do return Box{value=x.value} end fn identity() returns (r:Box[Nat[2]]) \
       ensures r.value==[3,7] do return Box{value=[3,7]} end"
  in
  ensure (Prove.success (Prove.run proof)) "generic record field contracts";
  let report = Prove.json proof (Prove.run proof) in
  ensure (Prove.replay proof report) "generic record proof replay";
  let stale =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (n, v) -> (n, if n = "rules_version" then `String "l-rules-9" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay proof stale)) "old record type identity replayed";
  let wrong =
    checked
      "record Pair[A,B] do first:A,second:B end fn copy(x:Pair[I64,I64]) returns (r:Pair[I64,I64]) \
       ensures r.first==x.first do return Pair{first=x.second,second=x.first} end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "distinct generic fields equated";
  let domain =
    checked
      "record Box[A] do value:A end fn consume(x:Box[I64]) returns (r:I64) do return x.value end \
       fn constant() returns (r:I64) ensures consume(Box{value=1/0})==7 do return 7 end"
  in
  ensure (not (Prove.success (Prove.run domain))) "generic constructor discarded a payload failure";
  let dimensions =
    checked
      "record Block[A,n:Nat] do data:Array[A,n] end fn count[n:Nat](x:Block[Nat,n]) returns \
       (r:Nat) requires n==3 ensures r==n do return n end fn main() returns (r:Nat) ensures r==3 \
       do return count(Block{data=[3,7,11]}) end"
  in
  ignore (Prove.admit dimensions);
  ensure (Prove.success (Prove.run dimensions)) "mixed generic record dimension contracts";
  let model =
    checked
      "record Pair[A,B] do first:A,second:B end record Block[A,n:Nat] do data:Array[A,n],tag:I64 \
       end fn first(p:Pair[I64,Nat]) returns (r:I64) do return p.first end fn \
       second(p:Pair[I64,Nat]) returns (r:Nat) do return p.second end fn \
       count[n:Nat](p:Block[I64,n]) returns (r:Nat) do return n end fn \
       at[n:Nat](p:Block[I64,n],i:Nat) returns (r:I64) do return p.data[i] end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x47454e; 2026; 12; 10 |] in
  let integer n = Interpret.Num (Syntax.I64, Z.of_int n)
  and nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
  for sample = 0 to 299 do
    let x = Random.State.int random 201 - 100 and y = Random.State.int random 101 in
    let pair = Interpret.Record ("Pair", [ ("first", integer x); ("second", nat y) ]) in
    let check entry arguments expected =
      let actual =
        match Interpret.run model ~entry arguments with
        | Ok value -> Ok (Interpret.display value)
        | Error f -> Error f.message
      in
      ensure (matches expected actual) ("independent generic record model: " ^ entry)
    in
    check "first" [ pair ] (Ok (string_of_int x));
    check "second" [ pair ] (Ok (string_of_int y));
    let n = sample mod 11 in
    let values = Array.init n (fun i -> integer (x - i)) in
    let block =
      Interpret.Record ("Block", [ ("data", Interpret.Vector values); ("tag", integer 7) ])
    in
    check "count" [ block ] (Ok (string_of_int n));
    let index = if sample mod 3 = 0 then n else max 0 (n - 1) in
    check "at"
      [ block; nat index ]
      (if index >= n then Error "BoundsError" else Ok (string_of_int (x - index)))
  done;
  with_file ".l" (fun file ->
      write file
        "record Box[A] do value:A end fn copy(x:Box[Nat]) returns (r:Box[Nat]) do return x end fn \
         main() returns (r:Unit) do return () end";
      let status, output, errors =
        execute "../bin/main.exe" [ "run"; file; "--entry"; "copy"; "--arg"; "Box{value=7}" ]
      in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "Box{value=7}" && errors = "")
        ("CLI generic record: " ^ errors));
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "boxes.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun file -> if Sys.file_exists file then Sys.remove file)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Boxes export record Box[A] do value:A end export record Block[A,n:Nat] do \
             data:Array[A,n] end export record Marker[A] do end signature fn \
             copy[n:Nat](x:Block[Box[I64],n]) returns (r:Block[Box[I64],n]) ensures r.data==x.data \
             end signature fn mark(x:I64) returns (r:Marker[Box[Nat]]) end fn \
             copy[m:Nat](values:Block[Box[I64],m]) returns (r:Block[Box[I64],m]) do return values \
             end fn mark(x:I64) returns (r:Marker[Box[Nat]]) do return Marker{} end";
          write application
            "import \"boxes.l\" as B fn main() returns (r:B::Block[B::Box[I64],2]) do return \
             B::copy(B::Block{data=[B::Box{value=3},B::Box{value=7}]}) end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "public mixed-parameter record interface";
          let admitted = Prove.admit program in
          ensure
            (matches (Ok "Boxes::Block{data=[Boxes::Box{value=3},Boxes::Box{value=7}]}")
               (interpreted admitted))
            "module generic type substitution";
          ensure
            (matches (Ok "Boxes::Block{data=[Boxes::Box{value=3},Boxes::Box{value=7}]}")
               (native admitted))
            "native module generic record";
          let status, output, errors =
            execute "../bin/main.exe"
              [
                "run";
                application;
                "--entry";
                "B::copy";
                "--arg";
                "B::Block{data=[B::Box{value=3},B::Box{value=7}]}";
              ]
          in
          ensure
            (status = Unix.WEXITED 0
            && String.trim output = "Boxes::Block{data=[Boxes::Box{value=3},Boxes::Box{value=7}]}"
            && errors = "")
            ("CLI mixed generic arguments: " ^ errors);
          let status, output, errors =
            execute "../bin/main.exe" [ "run"; application; "--entry"; "B::mark"; "--arg"; "7" ]
          in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = "Boxes::Marker{}" && errors = "")
            ("CLI phantom type preservation: " ^ errors);
          write library
            "module Boxes record Hidden do value:I64 end export record Marker[A] do end signature \
             fn leak() returns (r:Marker[Hidden]) end fn leak() returns (r:Marker[Hidden]) do \
             return Marker{} end";
          write application "import \"boxes.l\" as B fn main() returns (r:Unit) do return () end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:application);
               false
             with Diagnostic.Error _ -> true)
            "private type leaked through phantom generic argument"));
  Printf.printf "%d generic record, parameter identity, shape, and sanitized native checks passed\n"
    !checks
