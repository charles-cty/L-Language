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

let with_file suffix action =
  let path = Temp.file "l-ranked-values-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let checked source = Elaborate.parse_and_check ~file:"ranked-values.l" source

let write path text =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

let interpreted ?(elements = 10000) program =
  match Interpret.run ~limits:{ Interpret.steps = 100000; elements } program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let native ?(elements = 10000) ?(steps = 100000) ?(sanitize = true) ?address_space program =
  with_file "" (fun executable ->
      with_file ".out" (fun output ->
          with_file ".err" (fun errors ->
              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize
                ~limits:{ Interpret.steps; elements } program ~entry:"main";
              let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
              and stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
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
              | _ -> failwith ("native ranked value: " ^ read output ^ read errors))))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok v -> v | Error message -> message

(* Keep the two subtraction operands asymmetric: these cases distinguish frame
   replication from argument swapping and from accidental pointwise pairing. *)
let cases =
  [
    ( "fun main() => (r:(I64,Array[I64,3],Array[I64,2,2],I64)) do let f=rank(fun(x:I64)=>20-x,0) return \
       (f(3),f([1,4,9]),f(reshape([2,2],[2,5,11,17])),f(reshape([],[7]))) end",
      Ok "(17,[19,16,11],reshape([2,2],[18,15,9,3]),13)" );
    ("fun main() => (r:Array[I64,0]) do let f=rank(fun(x:I64)=>1/0,0) return f([]) end", Ok "[]");
    ( "fun main() => (r:Array[Nat,2]) do let f:Ranked[fn(Bytes) -> Nat,1]=rank(size,1) return \
       f(reshape([2,3],[1,2,3,4,5,6])) end",
      Ok "[3,3]" );
    ( "fun main() => (r:Array[I64,2,3]) do let f:Ranked[fn(Array[I64,3]) -> Array[I64,3],1]=rank(reverse,1) return \
       f(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "reshape([2,3],[9,3,1,10,5,2])" );
    ( "fun main() => (r:(Array[I64,2],Array[I64,2])) do let f:Ranked[fn(I64,I64) -> I64,0,0]=rank(sub,(0,0)) \
       return (f([9,7],2),f(20,[9,7])) end",
      Ok "([7,5],[11,13])" );
    ( "fun main() => (r:Array[I64,2]) do let f=rank(fun(row:Array[I64,3],v:I64)=>sum(row)-v,(1,0)) return \
       f(reshape([2,3],[1,3,9,2,5,10]),[2,3]) end",
      Ok "[11,14]" );
    ( "fun main() => (r:Array[I64,2,0,3]) do let f=rank(fun(x:I64)=>[1,2,3],0) return \
       f(reshape([2,0],[])) end",
      Ok "reshape([2,0,3],[])" );
    ( "fun main() => (r:Array[I64,0]) do let f:Ranked[fn(Array[I64,0]) -> I64,1]=rank(minimum,1) return \
       f(reshape([0,0],[])) end",
      Ok "[]" );
    ( "fun main() => (r:Array[I64,1]) do let f:Ranked[fn(Array[I64,0]) -> I64,1]=rank(minimum,1) return \
       f(reshape([1,0],[])) end",
      Error "DomainError: empty extremum" );
    ( "fun main() => (r:Array[I64,0]) do let f=rank(fun(row:Array[I64,2])=>1/0,1) let n:Nat=3 let \
       x:Array[I64,0,n]=reshape([0,3],[]) return f(x) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Array[I64,2]) do let f:Ranked[fn(I64,I64) -> I64,0,0]=rank(sub,(0,0)) let \
       n:Nat=3 let y:Array[I64,n]=[1,2,3] return f([9,7],y) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Array[I64,2]) do let f=rank(fun(x:I64)=>10/x,0) return f([2,0]) end",
      Error "DivisionByZero" );
    ( "fun main() => (r:Array[I64,1]) do let f:Ranked[fn(Array[I64,2]) -> I64,1]=rank(sum,1) return \
       f(reshape([1,2],[9223372036854775807,1])) end",
      Error "Overflow" );
    ( "fun make(n:I64) => (r:Ranked[fn(I64) -> I64,0]) do region work do let captured=[n,3] return \
       rank(fun(x:I64)=>captured[0]-x,0) end end fun main() => (r:Array[I64,3]) do let f=make(17) \
       region use do return f([2,5,11]) end end",
      Ok "[15,12,6]" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:Array[Bool,3]) do let \
       f:Ranked[fn(Bool) -> Bool,0]=rank(identity,0) return identity(f)([true,false,true]) end",
      Ok "[true,false,true]" );
    ( "fun keep[A](f:Ranked[fn(A) -> A,0]) => (r:Ranked[fn(A) -> A,0]) do return f end fun \
       apply[A,n:Nat](f:Ranked[fn(A) -> A,0],x:Array[A,n]) => (r:Array[A,n]) do return f(x) end \
       fun main() => (r:Array[Bool,2]) do let f=rank(fun(x:Bool)=>not x,0) return \
       apply(keep(f),[true,false]) end",
      Ok "[false,true]" );
    ( "record Box[A] do value:A end fun main() => (r:Array[I64,2]) do let b:Box[Ranked[fn(I64) -> \
       I64,0]]=Box{value=rank(fun(x:I64)=>9-x,0)} return b.value([2,5]) end",
      Ok "[7,4]" );
    ( "type Operation[A] = Run(A) | Stop fun main() => (r:Array[I64,2]) do let \
       op:Operation[Ranked[fn(I64) -> I64,0]]=Run(rank(fun(x:I64)=>9-x,0)) return match op with \
       Run(f)=>f([2,5]) Stop=>[0,0] end end",
      Ok "[7,4]" );
    ( "fun main() => (r:Array[I64,2]) do let fs:Array[Ranked[fn(I64) -> \
       I64,0],2]=[rank(fun(x:I64)=>9-x,0),rank(fun(x:I64)=>x-3,0)] return fs[1]([2,5]) end",
      Ok "[-1,2]" );
    ( "fun main() => (r:Array[I64,2]) do let f=rank(fun(x:I64)=>9-x,0) let g=fun(xs:Array[I64,2])=>f(xs) \
       return g([2,5]) end",
      Ok "[7,4]" );
    ( "fun main() => (r:Array[I64,2]) do let f=rank(fun(x:Array[I64,2])=>x[1]-x[0],0) let \
       xs:Array[Array[I64,2],2]=[[2,9],[5,11]] return f(xs) end",
      Ok "[7,6]" );
    ( "fun first(row:Array[I64,3]) => (r:I64) do return row[0] end fun main() => (r:Array[I64,2]) do \
       let f=rank(first,1) return f(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "[1,2]" );
    ( "fun rank(x:I64,y:I64) => (r:fn(I64) -> I64) do return fun(z:I64)=>z-x*y end fun main() \
       => (r:I64) do let f=rank(2,3) return f(11) end",
      Ok "5" );
    ( "fun sum(row:Array[I64,3]) => (r:I64) do return row[0] end fun main() => (r:Array[I64,2]) do let \
       f=rank(sum,1) return f(reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "[1,2]" );
    ( "fun main() => (r:Array[Nat,2,2]) do let n:Nat=2 let f=rank(fun(x:Nat)=>iota(n),0) return \
       f([1,2]) end",
      Ok "reshape([2,2],[0,1,0,1])" );
    ( "fun main() => (r:Array[I64,2]) do let f=rank(if 1/0==0 then fun(x:I64)=>x else fun(x:I64)=>x \
       end,0) return f([1,2]) end",
      Error "DivisionByZero" );
    ( "fun main() => (r:Array[I64,2]) do let f=rank(fun(x:I64)=>[1][2],0) return f([1,2]/0) end",
      Error "DivisionByZero" );
  ]

let rejected =
  [
    "fun main() => (r:I64) do let n:Nat=0 let f=rank(fun(x:I64)=>x,n) return 1 end";
    "fun main() => (r:I64) do let f=rank(fun(x:I64)=>x,-1) return 1 end";
    "fun main() => (r:I64) do let f=rank(fun(x:I64)=>x,(0,0)) return 1 end";
    "fun main() => (r:I64) do let f=rank(fun(x:I64)=>x,1) return 1 end";
    "fun main() => (r:I64) do let f:Ranked[I64,0]=1 return 1 end";
    "fun main() => (r:I64) do let f:Ranked[fn(I64) -> I64,1]=rank(fun(x:I64)=>x,1) return 1 end";
    "fun main() => (r:I64) do let f=rank(sum,1) return 1 end";
    "fun main() => (r:I64) do var n:I64=3 let f=rank(fun(x:I64)=>x-n,0) return 1 end";
    "fun main() => (r:I64) do var xs=[1,2] borrow splitMut(xs,1) as (left,right) do let \
     f=rank(fun(x:I64)=>x,0) end return 1 end";
    "fun read(x:I64) => (r:I64) effects { files } do let bytes=perform files.read(\"unused\") \
     return x end fun main() => (r:I64) do let f=rank(read,0) return 1 end";
    "fun main() => (r:Array[Nat,2,3]) do let f=rank(fun(n:Nat)=>iota(n),0) return f([2,3]) end";
    "fun main() => (r:Array[I64,2]) do let f=rank(fun(x:I64)=>x,0) return f([1,2],[3,4]) end";
    "fun main() => (r:Array[I64,2]) do let f=rank(fun(row:Array[I64,2])=>row[0],1) return f([1,2]) end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith
            (Printf.sprintf "ranked value case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual = interpreted program in
      ensure (matches expected actual)
        (Printf.sprintf "ranked interpreter %d: %s" index (describe actual));
      let actual = native program in
      ensure (matches expected actual)
        (Printf.sprintf "ranked native %d: %s" index (describe actual)))
    cases;
  List.iteri
    (fun index source ->
      try
        ignore (checked source |> Prove.admit);
        failwith (Printf.sprintf "accepted invalid ranked case %d" index)
      with Diagnostic.Error _ -> incr checks)
    rejected;
  let budget =
    checked
      "fun main() => (r:Array[I64,2]) do let f:Ranked[fn(Array[I64,0]) -> I64,1]=rank(sum,1) return \
       f(reshape([2,0],[])) end"
    |> Prove.admit
  in
  List.iter
    (fun elements ->
      let expected = if elements = 3 then Error "ResourceExhausted" else Ok "[0,0]" in
      ensure
        (matches expected (interpreted ~elements budget))
        "ranked allocation boundary interpreter";
      ensure (matches expected (native ~elements budget)) "ranked allocation boundary native")
    [ 3; 4 ];
  let models =
    checked
      "fun difference[m:Nat,n:Nat](x:Array[I64,m,n],y:Array[I64,n]) => (r:Array[I64,m,n]) do let \
       f:Ranked[fn(I64,I64) -> I64,0,0]=rank(sub,(0,0)) let rows=rank(fun(row:Array[I64,n])=>f(row,y),1) \
       return rows(x) end fun reverseRows[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m,n]) do let \
       f:Ranked[fn(Array[I64,n]) -> Array[I64,n],1]=rank(reverse,1) return f(x) end"
    |> Prove.admit
  in
  let integer n = Interpret.Num (Syntax.I64, Z.of_int n) in
  let random = Random.State.make [| 0x52414e4b; 0x56414c |] in
  for rows = 0 to 6 do
    for columns = 0 to 6 do
      let values = Array.init (rows * columns) (fun _ -> Random.State.int random 201 - 100) in
      let offsets = Array.init columns (fun _ -> Random.State.int random 71 - 35) in
      let input = Interpret.Matrix ([ rows; columns ], Array.map integer values) in
      let difference = Array.mapi (fun i n -> integer (n - offsets.(i mod columns))) values in
      let reversed =
        Array.init (Array.length values) (fun i ->
            integer values.((i / columns * columns) + columns - 1 - (i mod columns)))
      in
      List.iter
        (fun (entry, args, expected) ->
          match Interpret.run models ~entry args with
          | Ok actual ->
              ensure
                (Interpret.equal actual (Interpret.Matrix ([ rows; columns ], expected)))
                ("independent ranked model " ^ entry)
          | Error failure -> failwith failure.message)
        [
          ("difference", [ input; Interpret.Vector (Array.map integer offsets) ], difference);
          ("reverseRows", [ input ], reversed);
        ]
    done
  done;
  let once =
    checked
      "fun make() => (r:fn(I64) -> I64) do let captured=[7,3] return fun(x:I64)=>captured[0]-x end \
       fun main() => (r:Array[I64,3]) do let f=rank(make(),0) return f([1,2,5]) end"
    |> Prove.admit
  in
  List.iter
    (fun elements ->
      let expected = if elements = 7 then Error "ResourceExhausted" else Ok "[6,5,2]" in
      ensure
        (matches expected (interpreted ~elements once))
        "callback construction allocation interpreter";
      ensure (matches expected (native ~elements once)) "callback constructed once native")
    [ 7; 8 ];
  let identity =
    checked
      "fun identity[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m,n]) ensures r==x do let \
       f=rank(fun(v:I64)=>v,0) return f(x) end"
  in
  let results = Prove.run identity in
  ensure (Prove.success results) "stored scalar rank identity";
  let report = Prove.json identity results in
  ensure (Prove.replay identity report) "stored rank proof replay";
  let old =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (k, v) -> (k, if k = "rules_version" then `String "l-rules-20" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay identity old)) "stored rank stale rules accepted";
  List.iter
    (fun (premise, expected) ->
      let source =
        "fun identity[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m,n]) " ^ premise
        ^ " ensures r==x do let f=rank(fun(row:Array[I64,2])=>row,1) have f(x)==x by reflexivity return \
           f(x) end"
      in
      let program = checked source in
      ensure (Prove.success (Prove.run program) = expected) "stored rank identity cell-domain guard")
    [ ("", false); ("requires n==2", true) ];
  let partial =
    checked
      "fun main() => (r:Array[I64,2]) ensures r==rank(if 1/0==0 then fun(x:I64)=>x else fun(x:I64)=>x \
       end,0)([1,2]) do return [1,2] end"
  in
  ensure
    (not (Prove.success (Prove.run partial)))
    "stored identity hid callback construction failure";
  let unknown =
    checked "total fun apply(f:Ranked[fn(I64) -> I64,0],x:Array[I64,2]) => (r:Array[I64,2]) do return f(x) end"
  in
  ensure (not (Prove.success (Prove.run unknown))) "unknown ranked callback certified total";
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "library.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module R signature fun keep[A,n:Nat](f:Ranked[fn(Array[A,n]) -> \
             Array[A,n],1],xs:Array[A,n]) => (r:Ranked[fn(Array[A,n]) -> Array[A,n],1]) end \
             signature fun make(n:I64) => (r:Ranked[fn(I64) -> I64,0]) end fun \
             keep[B,m:Nat](operation:Ranked[fn(Array[B,m]) -> Array[B,m],1],input:Array[B,m]) => \
             (result:Ranked[fn(Array[B,m]) -> Array[B,m],1]) do return operation end fun \
             make(value:I64) => (result:Ranked[fn(I64) -> I64,0]) do region storage do return \
             rank(fun(x:I64)=>value-x,0) end end";
          write application
            "import \"library.l\" as R fun main() => (r:(Array[I64,2],Array[I64,2,3])) do let \
             f=R::make(19) let g:Ranked[fn(Array[I64,3]) -> Array[I64,3],1]=rank(reverse,1) let \
             h=R::keep(g,[0,0,0]) return (f([2,7]),h(reshape([2,3],[1,3,9,2,5,10]))) end";
          let program =
            L_language.Modules.load ~file:application |> Elaborate.check |> Prove.admit
          in
          let expected = Ok "([17,12],reshape([2,3],[9,3,1,10,5,2]))" in
          ensure
            (matches expected (interpreted program))
            "module ranked signatures and lifetime interpreter";
          ensure (matches expected (native program)) "module ranked signatures and lifetime native"));
  let integers =
    checked
      "fun main() => (r:I64) do let f:Ranked[fn(Integer) -> Integer,0]=rank(fun(x:Integer)=>x,0) \
       return 1 end"
    |> Prove.admit
  in
  ensure
    (try
       ignore (Lower.lower integers ~entry:"main");
       false
     with Diagnostic.Error (_, message) ->
       String.starts_with ~prefix:"native Integer execution is unsupported" message)
    "ranked interface bypassed native Integer restriction";
  let reclamation =
    checked
      "fun main() => (r:Array[Nat,128]) do let f=rank(fun(x:Nat)=>size(iota(20000)),0) return \
       f(iota(128)) end"
    |> Prove.admit
  in
  let expected =
    Interpret.Vector (Array.make 128 (Interpret.Num (Syntax.Nat, Z.of_int 20000)))
    |> Interpret.display
  in
  ensure
    (matches (Ok expected)
       (native ~sanitize:false ~address_space:67_108_864 ~steps:5_000_000 ~elements:2_560_256
          reclamation))
    "stored rank dynamic callbacks retain cell scratch";
  let program =
    checked
      "fun apply(f:Ranked[fn(I64) -> I64,0],xs:Array[I64,2]) => (r:Array[I64,2]) do return f(xs) end fun main() \
       => (r:Array[I64,2]) do let offset:I64=7 let f=rank(fun(x:I64)=>offset-x,0) return \
       apply(f,[2,5]) end"
  in
  ignore (Prove.admit program);
  with_file ".analysis" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      Fun.protect
        ~finally:(fun () ->
          Array.iter
            (fun name -> Sys.remove (Filename.concat directory name))
            (Sys.readdir directory);
          Unix.rmdir directory)
        (fun () ->
          Facts.run ~rules:"../analysis/analysis.dl" ~directory program;
          let projection = Facts.project program in
          let rows relation =
            read (Filename.concat directory (relation ^ ".csv"))
            |> String.split_on_char '\n'
            |> List.filter (fun s -> s <> "")
            |> List.map (fun row -> String.split_on_char '\t' row |> List.map int_of_string)
          in
          let apply =
            (List.find
               (fun (s : Facts.symbol) -> s.category = "function" && s.name = "apply")
               projection.symbols)
              .id
          in
          ensure
            (List.exists
               (function [ _; caller; _ ] -> caller = apply | _ -> false)
               (rows "CallTarget"))
            "rank wrappers lost closure call target";
          ensure
            (List.exists (fun (f : Facts.fact) -> f.relation = "CaptureValue") projection.facts)
            "stored rank lost immutable capture";
          ensure
            (List.exists
               (fun (f : Facts.fact) -> f.relation = "OpenFunctionValue")
               projection.facts)
            "ranked parameter lost open-call summary"));
  Printf.printf "%d stored-rank, interface, shape, lifetime, and native checks passed\n" !checks
