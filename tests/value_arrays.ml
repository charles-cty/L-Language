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
  let path = Temp.file "l-value-array-" suffix in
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

let checked text = Elaborate.parse_and_check ~file:"value-arrays.l" text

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
      | _, output, errors -> failwith ("native value array: " ^ output ^ errors))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok text -> text | Error error -> error

let cases =
  [
    ( "fun main() => (r:Nat) do let xs:Array[Array[Nat,2],1]=[[3,7]] return \
       size(update(xs,0,compress([true,false],[11,13]))) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Nat) do let xs:Array[Array[Nat,2],1]=[[3,7]] let \
       replacements:Array[Bytes,1]=[iota(1)] return size(scatter(xs,[0],replacements)) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Array[Nat,1]) do let xs:Array[Bytes,1]=[iota(1)] return \
       rank(fun(x:Array[Nat,2])=>size(x),0)(xs) end",
      Error "ShapeMismatch" );
    ( "fun sizeRows[n:Nat,m:Nat](w:Array[Nat,n],rows:Array[Array[Nat,n],m]) => (r:Nat) do return m end fun \
       main() => (r:Nat) do return sizeRows([3,7],[[11,13],[17,19]]) end",
      Ok "2" );
    ( "fun sizeRows[n:Nat,m:Nat](w:Array[Nat,n],rows:Array[Array[Nat,n],m]) => (r:Nat) do return m end fun \
       main() => (r:Nat) do return sizeRows([3,7],[]) end",
      Ok "0" );
    ( "fun sizeRows[n:Nat,m:Nat](w:Array[Nat,n],rows:Array[Array[Nat,n],m]) => (r:Nat) do return m end fun \
       main() => (r:Nat) do return sizeRows([3,7],[[11]]) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:I64) do let fs=map(fun(i:I64)=>fun(x:I64)=>i-x,[3,7]) return fs[1](2) end",
      Ok "5" );
    ( "record Row do values:Array[Nat,2] end fun main() => (r:Nat) do let \
       fs=tabulate([2],fun(i:Nat)=>Row{values=[3,7]}) return fs[1].values[0] end",
      Ok "3" );
    ( "type Option[A] = None | Some(A) fun main() => (r:Array[Option[Array[I64,2]],2]) do return \
       [None,Some([3,7])] end",
      Ok "[None,Some([3,7])]" );
    ( "fun use(f:fn(Array[Bytes,2]) -> Nat) => (r:Nat) do return f([iota(1),iota(2)]) end fun \
       main() => (r:Nat) do let f=fun(xs:Array[Array[Nat,2],2])=>size(xs) return use(f) end",
      Error "ShapeMismatch" );
    ( "fun use(f:fn(Array[Bytes,0]) -> Nat) => (r:Nat) do return f([]) end fun main() => \
       (r:Nat) do let f=fun(xs:Array[Array[Nat,2],0])=>size(xs) return use(f) end",
      Ok "0" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Point) do let seed=Point{x=0,y=7} let \
       xs=scanl(fun(p:Point,n:I64)=>Point{x=n,y=p.y},seed,[3,11]) return xs[2] end",
      Ok "Point{x=11,y=7}" );
    ( "fun main() => (r:Array[(Nat,Nat),0,3]) do return tabulate([0,3],fun(i:(Nat,Nat))=>i) end",
      Ok "reshape([0,3],[])" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       [Point{y=7,x=3},Point{x=11,y=13}] end",
      Ok "[Point{x=3,y=7},Point{x=11,y=13}]" );
    ( "type Option[A] = None | Some(A) fun main() => (r:Array[Option[Nat],3]) do return \
       [Some(3),None,Some(7)] end",
      Ok "[Some(3),None,Some(7)]" );
    ("fun main() => (r:Array[(I64,Nat),2]) do return [(3,7),(11,13)] end", Ok "[(3,7),(11,13)]");
    ( "fun main() => (r:Array[Result[I64,String],2]) do return [Ok(3),Err(\"L\")] end",
      Ok "[Ok(3),Err(\"L\")]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:I64) do let \
       ps=[Point{y=7,x=3},Point{x=11,y=13}] return ps[1].y end",
      Ok "13" );
    ( "type Option[A] = None | Some(A) fun main() => (r:Nat) do let \
       xs:Array[Option[Nat],2]=[None,Some(7)] return match xs[1] with None=>0 Some(value)=>value \
       end end",
      Ok "7" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,0]) do return [] end",
      Ok "[]" );
    ( "type Option[A] = None | Some(A) fun main() => (r:Array[Option[I64],0,3]) do return \
       reshape([0,3],[]) end",
      Ok "reshape([0,3],[])" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:I64) do let \
       ps:Array[Point]=reshape([],[Point{x=3,y=7}]) return ps[()].y end",
      Ok "7" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do let \
       ps=[Point{x=3,y=7},Point{x=11,y=13}] return ps[[1,0]] end",
      Ok "[Point{x=11,y=13},Point{x=3,y=7}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       update([Point{x=3,y=7},Point{x=11,y=13}],0,Point{x=17,y=19}) end",
      Ok "[Point{x=17,y=19},Point{x=11,y=13}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       scatter([Point{x=3,y=7},Point{x=11,y=13}],[1],[Point{x=17,y=19}]) end",
      Ok "[Point{x=3,y=7},Point{x=17,y=19}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       select([true,false],[Point{x=3,y=7},Point{x=11,y=13}],Point{x=17,y=19}) end",
      Ok "[Point{x=3,y=7},Point{x=17,y=19}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       reverse([Point{x=3,y=7},Point{x=11,y=13}]) end",
      Ok "[Point{x=11,y=13},Point{x=3,y=7}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,1]) do return \
       compress([false,true],[Point{x=3,y=7},Point{x=11,y=13}]) end",
      Ok "[Point{x=11,y=13}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       concat(take(1,[Point{x=3,y=7},Point{x=11,y=13}]),[Point{x=17,y=19}]) end",
      Ok "[Point{x=3,y=7},Point{x=17,y=19}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Bool) do let ps=[Point{x=3,y=7}] \
       return ps==[Point{x=3,y=7}] end",
      Ok "true" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Bool) do return \
       [Point{x=3,y=7}]==[Point{x=7,y=3}] end",
      Ok "false" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[I64,2]) do return \
       map(fun(p:Point)=>p.y,[Point{x=3,y=7},Point{x=11,y=13}]) end",
      Ok "[7,13]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       map(fun(x:I64)=>Point{x=x,y=7},[3,11]) end",
      Ok "[Point{x=3,y=7},Point{x=11,y=7}]" );
    ( "type Option[A] = None | Some(A) fun main() => (r:Array[Option[I64],2]) do return \
       map(fun(x:I64)=>Some(x),[3,7]) end",
      Ok "[Some(3),Some(7)]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       tabulate([2],fun(i:Nat)=>Point{x=3,y=7}) end",
      Ok "[Point{x=3,y=7},Point{x=3,y=7}]" );
    ( "type Option[A] = None | Some(A) fun main() => (r:Array[Option[Nat],3]) do return \
       tabulate([3],fun(i:Nat)=>Some(i)) end",
      Ok "[Some(0),Some(1),Some(2)]" );
    ( "fun main() => (r:Array[(Nat,Nat),2,2]) do return tabulate([2,2],fun(i:(Nat,Nat))=>i) end",
      Ok "reshape([2,2],[(0,0),(0,1),(1,0),(1,1)])" );
    ( "fun main() => (r:Array[fn(I64) -> I64,2]) do let n:I64=7 return \
       [fun(x:I64)=>n-x,fun(x:I64)=>x] end",
      Ok "[<function>,<function>]" );
    ( "fun main() => (r:I64) do let fs=[fun(x:I64)=>7-x,fun(x:I64)=>11-x] return fs[1](3) end",
      Ok "8" );
    ( "fun main() => (r:Array[Array[Nat,2],2]) do return [[3,7],[11,13]] end",
      Ok "[[3,7],[11,13]]" );
    ("fun main() => (r:Array[Bytes,2]) do return [iota(1),iota(3)] end", Ok "[[0],[0,1,2]]");
    ( "fun main() => (r:Array[Nat,2]) do let xs:Array[Bytes,2]=[iota(1),iota(3)] return \
       map(fun(x:Bytes)=>size(x),xs) end",
      Ok "[1,3]" );
    ( "fun main() => (r:Array[Array[Nat,2],2]) do return tabulate([2],fun(i:Nat)=>[3,7]) end",
      Ok "[[3,7],[3,7]]" );
    ( "fun main() => (r:Array[Nat,2]) do let xs=[[3,7],[11,13]] return \
       rank(fun(x:Array[I64,2])=>size(x),0)(xs) end",
      Ok "[2,2]" );
    ( "fun main() => (r:Array[Nat,2,2]) do let xs:Array[Array[Nat,2],2]=[[3,7],[11,13]] return \
       rank(fun(x:Array[Nat,2])=>x,0)(xs) end",
      Ok "reshape([2,2],[3,7,11,13])" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[I64,2]) do return \
       rank(fun(p:Point)=>p.y,0)([Point{x=3,y=7},Point{x=11,y=13}]) end",
      Ok "[7,13]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       rank(fun(x:I64)=>Point{x=x,y=7},0)([3,11]) end",
      Ok "[Point{x=3,y=7},Point{x=11,y=7}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,0]) do let \
       ps:Array[Point,0]=[] return rank(fun(p:Point)=>p,0)(ps) end",
      Ok "[]" );
    ( "record Row do data:Array[Nat,2] end fun make() => (r:Array[Row,2]) do region local do return \
       [Row{data=[3,7]},Row{data=[11,13]}] end end fun main() => (r:Nat) do return \
       make()[1].data[1] end",
      Ok "13" );
    ( "record Point do x:I64,y:I64 end fun make() => (r:fn(Nat) -> Array[Point,2]) do region local \
       do let ps=[Point{x=3,y=7},Point{x=11,y=13}] return fun(i:Nat)=>ps end end fun main() => \
       (r:I64) do return make()(0)[1].y end",
      Ok "13" );
    ( "fun make() => (r:Array[fn(Nat) -> I64,2]) do region local do let xs=[3,7] return \
       [fun(i:Nat)=>xs[i],fun(i:Nat)=>xs[0]] end end fun main() => (r:I64) do return \
       make()[0](1) end",
      Ok "7" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do var \
       ps:Array[Point,2]=[Point{x=3,y=7},Point{x=11,y=13}] let saved=ps region local do \
       ps:=update(ps,0,Point{x=17,y=19}) end return saved end",
      Ok "[Point{x=3,y=7},Point{x=11,y=13}]" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       [Point{x=1/0,y=7},Point{x=9223372036854775807+1,y=13}] end",
      Error "DivisionByZero" );
    ( "fun main() => (r:Array[Array[Nat,2],2]) do return [compress([true,false],[3,7]),[11,13]] end",
      Error "ShapeMismatch" );
    ( "record Row do data:Array[Nat,2] end fun main() => (r:Array[Row,2]) do return \
       [Row{data=[3,7]},Row{data=compress([true,false],[11,13])}] end",
      Error "ShapeMismatch" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Point) do let xs:Array[Point,0]=[] \
       return xs[0] end",
      Error "BoundsError" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Bool) do return forall p in \
       [Point{x=3,y=7},Point{x=11,y=13}]. p.y>p.x end",
      Ok "true" );
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith
            (Printf.sprintf "value array case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual = interpreted program in
      ensure (matches expected actual)
        (Printf.sprintf "value array interpreter %d: %s" index (describe actual));
      let actual = native program in
      ensure (matches expected actual)
        (Printf.sprintf "value array native %d: %s" index (describe actual)))
    cases;
  let rejected =
    [
      "fun main() => (r:Array[Array[Nat,2],2]) do return sort([[3,7],[11,13]]) end";
      "fun main() => (r:Bool) do return sorted([[3,7],[11,13]]) end";
      "record A do value:I64 end record B do value:I64 end fun main() => (r:Array[A,1]) do \
       return [B{value=7}] end";
      "type Option[A] = None | Some(A) fun main() => (r:Array[Option[Nat],2]) do return \
       [Some(3),Some(true)] end";
      "fun main() => (r:Array[Array[I64,2],2]) do return [[3,7],[11]] end";
      "fun main() => (r:Bool) do let xs=[fun(x:I64)=>x] return xs==xs end";
      "record Row do data:Array[Nat,2] end fun main() => (r:Array[Row,1]) do let \
       xs:Array[Bytes,1]=[iota(1)] return map(fun(x:Bytes)=>Row{data=x},xs) end";
      "fun main() => (r:()) do var xs:Array[(I64,I64),1]=[(3,7)] borrow splitMut(xs,0) as \
       (a,b) do return () end end";
      "record Box do value:I64 end fun main() => (r:()) do var xs:Array[I64,2]=[3,7] borrow \
       splitMut(xs,1) as (left,right) do let values=[left] end return () end";
      "type Array[A] = Wrap(A) fun main() => (r:()) do return () end";
      "record Array do value:I64 end fun main() => (r:()) do return () end";
      "fun count[n:Nat](xs:Array[Array[Nat,n],2]) => (r:Nat) do return n end";
    ]
  in
  List.iteri
    (fun i text ->
      ensure
        (try
           ignore (checked text);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "value array rejection %d" i))
    rejected;
  let budget =
    checked
      "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
       [Point{x=3,y=7},Point{x=11,y=13}] end"
    |> Prove.admit
  in
  for elements = 0 to 7 do
    let limits = { Interpret.default_limits with elements } in
    let expected =
      if elements < 6 then Error "ResourceExhausted" else Ok "[Point{x=3,y=7},Point{x=11,y=13}]"
    in
    ensure
      (matches expected (interpreted ~limits budget))
      "value array interpreter allocation boundary";
    ensure (matches expected (native ~limits budget)) "value array native allocation boundary"
  done;
  let good =
    checked
      "record Point do x:I64,y:I64 end fun main() => (r:I64) ensures [Point{x=3,y=7}][0].y==7 \
       do return 7 end"
  in
  ensure (Prove.success (Prove.run good)) "known record array projection proof";
  let report = Prove.json good (Prove.run good) in
  ensure (Prove.replay good report) "general array proof replay";
  let old =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (n, v) -> (n, if n = "rules_version" then `String "l-rules-7" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay good old)) "old array proof rules accepted";
  let lengths =
    checked
      "fun different(xs:Array[Array[Nat,2],1],ys:Array[Array[Nat,3],1]) => (r:Bool) ensures r do return \
       size(xs[0])==size(ys[0]) end"
  in
  ensure (not (Prove.success (Prove.run lengths))) "scalar indexing erased nested element lengths";
  let rank =
    checked
      "fun flattened(xs:Array[Array[Nat,2],3]) => (r:Array[Nat,3,2]) ensures size(r)==3 do return \
       rank(fun(x:Array[Nat,2])=>x,0)(xs) end"
  in
  ensure
    (not (Prove.success (Prove.run rank)))
    "rank zero confused a nested array with its flattened result";
  let domain =
    checked
      "fun main() => (r:Nat) ensures size([compress([true,false],iota(2))])==1 do return 1 end"
  in
  ensure (Prove.success (Prove.run domain)) "unused dynamic element shape changed outer length";
  let domain =
    checked
      "fun main() => (r:Nat) ensures size([iota(2),compress([true,false],iota(2))])==2 do \
       return 2 end"
  in
  ensure (not (Prove.success (Prove.run domain))) "array length rule erased element shape failure";
  let model =
    checked
      "record Point do x:I64,y:I64 end fun pick[n:Nat](xs:Array[Point,n],i:Nat) => (r:Point) \
       do return xs[i] end fun change[n:Nat](xs:Array[Point,n],i:Nat,p:Point) => \
       (r:Array[Point,n]) do return update(xs,i,p) end fun \
       filterSum[n:Nat](xs:Array[Point,n],mask:Array[Bool,n]) => (r:I64) do return \
       foldl(fun(acc:I64,p:Point)=>acc-p.x,0,compress(mask,xs)) end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x56414c; 2026; 12; 10 |] in
  let point (x, y) =
    Interpret.Record
      ( "Point",
        [
          ("x", Interpret.Num (Syntax.I64, Z.of_int x));
          ("y", Interpret.Num (Syntax.I64, Z.of_int y));
        ] )
  in
  let vector points = Interpret.Vector (Array.of_list (List.map point points)) in
  for sample = 0 to 299 do
    let n = sample mod 13 in
    let points =
      List.init n (fun _ -> (Random.State.int random 201 - 100, Random.State.int random 201 - 100))
    in
    let masks = List.init n (fun _ -> Random.State.bool random) in
    let index = if sample mod 3 = 0 then n else max 0 (n - 1) in
    let position = Interpret.Num (Syntax.Nat, Z.of_int index) in
    let replacement = (Random.State.int random 101, Random.State.int random 101) in
    let check entry arguments expected =
      let actual =
        match Interpret.run model ~entry arguments with
        | Ok value -> Ok (Interpret.display value)
        | Error f -> Error f.message
      in
      ensure (matches expected actual) ("independent value array model: " ^ entry)
    in
    check "pick"
      [ vector points; position ]
      (if index >= n then Error "BoundsError"
       else Ok (Interpret.display (point (List.nth points index))));
    check "change"
      [ vector points; position; point replacement ]
      (if index >= n then Error "BoundsError"
       else
         Ok
           (Interpret.display
              (vector (List.mapi (fun i p -> if i = index then replacement else p) points))));
    check "filterSum"
      [
        vector points; Interpret.Vector (Array.of_list (List.map (fun x -> Interpret.Bool x) masks));
      ]
      (Ok
         (string_of_int
            (List.fold_left2 (fun acc (x, _) keep -> if keep then acc - x else acc) 0 points masks)))
  done;
  with_file ".l" (fun file ->
      write file
        "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2]) do return \
         [Point{x=3,y=7},Point{x=11,y=13}] end";
      let status, output, errors = execute "../bin/main.exe" [ "run"; file ] in
      ensure
        (status = Unix.WEXITED 0
        && String.trim output = "[Point{x=3,y=7},Point{x=11,y=13}]"
        && errors = "")
        "CLI value array result");
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "shapes.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun file -> if Sys.file_exists file then Sys.remove file)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Shapes export record Point do x:I64,y:I64 end export type Option[A] = None | \
             Some(A) signature fun flipped[n:Nat](xs:Array[Point,n]) => (r:Array[Point,n]) end \
             fun flipped[m:Nat](points:Array[Point,m]) => (r:Array[Point,m]) do return \
             reverse(points) end";
          write application
            "import \"shapes.l\" as S fun main() => (r:Array[S::Option[S::Point],2]) do return \
             [S::None,S::Some(S::Point{x=3,y=7})] end";
          let program =
            L_language.Modules.load ~file:application |> Elaborate.check |> Prove.admit
          in
          ensure
            (matches (Ok "[Shapes::None,Shapes::Some(Shapes::Point{x=3,y=7})]")
               (interpreted program))
            "module array element type namespace";
          ensure
            (matches (Ok "[Shapes::None,Shapes::Some(Shapes::Point{x=3,y=7})]") (native program))
            "native array module lifetime";
          let status, output, errors =
            execute "../bin/main.exe"
              [
                "run";
                application;
                "--entry";
                "S::flipped";
                "--arg";
                "[S::Point{x=3,y=7},S::Point{x=11,y=13}]";
              ]
          in
          ensure
            (status = Unix.WEXITED 0
            && String.trim output = "[Shapes::Point{x=11,y=13},Shapes::Point{x=3,y=7}]"
            && errors = "")
            ("CLI general array adapter: " ^ errors);
          write library
            "module Shapes record Hidden do value:I64 end signature fun expose() => \
             (r:Array[Hidden,0]) end fun expose() => (r:Array[Hidden,0]) do return [] end";
          write application "import \"shapes.l\" as S fun main() => (r:()) do return () end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:application);
               false
             with Diagnostic.Error _ -> true)
            "private array element type leaked through signature"));
  Printf.printf "%d general value-array, shape, lifetime, and sanitized native checks passed\n"
    !checks
