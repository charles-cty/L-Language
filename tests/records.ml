open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"records.l" source

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-record-" suffix in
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

let native ?(limits = Interpret.default_limits) program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true ~limits
        program ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, output, "" -> Ok (String.trim output)
      | Unix.WEXITED 2, "", errors -> Error (String.trim errors)
      | _, output, errors -> failwith ("native record execution: " ^ output ^ errors))

let interpreted ?(limits = Interpret.default_limits) program =
  match Interpret.run ~limits program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok value -> value | Error message -> message

let cases =
  [
    ( "record Packet[n:Nat] do data:Nat[n] end fn make[n:Nat](p:Packet[n]) returns (r:Packet[n] -> \
       I64) do return fn(q:Packet[n])=>7 end fn main() returns (r:I64) do let \
       f=make(Packet{data=compress([true,true,true],[3,7,11])}) return f(Packet{data=[3,7]}) end",
      Error "ShapeMismatch" );
    ( "record Packet[n:Nat] do data:Nat[n] end fn make[n:Nat](p:Packet[n]) returns (r:Packet[n] -> \
       I64) do return fn(q:Packet[n])=>7 end fn main() returns (r:I64) do let \
       f=make(Packet{data=compress([true,true,true],[3,7,11])}) return f(Packet{data=[3,7,11]}) \
       end",
      Ok "7" );
    ( "record Point do x:I64,y:I64 end fn main() returns (r:Point) do return Point{y=7,x=3} end",
      Ok "Point{x=3,y=7}" );
    ( "record Point do x:I64,y:I64 end fn main() returns (r:I64) do let p=Point{x=3,y=7} return \
       p.y-p.x end",
      Ok "4" );
    ("record Empty do end fn main() returns (r:Empty) do return Empty{} end", Ok "Empty{}");
    ( "record State do value:Unit,ready:Bool,text:String end fn main() returns (r:State) do return \
       State{text=\"L\",value=(),ready=true} end",
      Ok "State{value=(),ready=true,text=\"L\"}" );
    ( "record Point do x:I64,y:I64 end record Box do point:Point,label:String end fn main() \
       returns (r:I64) do let b=Box{label=\"L\",point=Point{y=7,x=3}} return b.point.y end",
      Ok "7" );
    ( "record Point do x:I64,y:I64 end fn main() returns (r:Bool) do return \
       Point{x=3,y=7}==Point{y=7,x=3} end",
      Ok "true" );
    ( "record Point do x:I64,y:I64 end fn main() returns (r:Bool) do return \
       Point{x=3,y=7}!=Point{y=3,x=7} end",
      Ok "true" );
    ( "record Point do x:I64,y:I64 end fn main() returns (r:Point) do return \
       Point{y=9223372036854775807+1,x=1/0} end",
      Error "Overflow" );
    ( "record Point do x:I64,y:I64 end fn main() returns (r:Point) do return \
       Point{x=1/0,y=9223372036854775807+1} end",
      Error "DivisionByZero" );
    ( "record Row do data:I64[2] end fn main() returns (r:I64) do return \
       Row{data=compress([true,false],[3,7])}.data[0] end",
      Error "ShapeMismatch" );
    ( "record Row do data:I64[2] end fn main() returns (r:Row) do return \
       Row{data=compress([true,true],[3,7])} end",
      Ok "Row{data=[3,7]}" );
    ( "record Packet[n:Nat] do data:Nat[n] end fn count[n:Nat](p:Packet[n]) returns (r:Nat) do \
       return n end fn main() returns (r:Nat) do return count(Packet{data=[3,7,11]}) end",
      Ok "3" );
    ( "record Packet[n:Nat] do data:Nat[n] end fn copy[n:Nat](p:Packet[n]) returns (r:Packet[n]) \
       do return p end fn main() returns (r:Packet[2]) do return copy(Packet{data=[3,7]}) end",
      Ok "Packet{data=[3,7]}" );
    ( "record Packet[n:Nat] do data:Nat[n] end fn main() returns (r:Packet[0]) do return \
       Packet{data=[]} end",
      Ok "Packet{data=[]}" );
    ( "record Packet[n:Nat] do data:Nat[n] end record Pair[n:Nat] do a:Packet[n],b:Nat[n] end fn \
       count[n:Nat](p:Pair[n]) returns (r:Nat) do return n end fn main() returns (r:Nat) do return \
       count(Pair{a=Packet{data=[3,7]},b=[11,13]}) end",
      Ok "2" );
    ( "record Packet[n:Nat] do data:Nat[n] end fn count[n:Nat](p:(Packet[n],I64)) returns (r:Nat) \
       do return n end fn main() returns (r:Nat) do let p:Packet[3]=Packet{data=[3,7,11]} return \
       count((p,0)) end",
      Ok "3" );
    ( "record Grid[m:Nat,n:Nat] do data:I64[m,n] end fn axis[m:Nat,n:Nat](g:Grid[m,n]) returns \
       (r:Nat) do return m*10+n end fn main() returns (r:Nat) do return \
       axis(Grid{data=reshape([0,3],[])}) end",
      Ok "3" );
    ( "record Pair[n:Nat] do a:Nat[n],b:Nat[n] end fn count[n:Nat](p:Pair[n]) returns (r:Nat) do \
       return n end fn main() returns (r:Nat) do return \
       count(Pair{a=compress([true,false],[3,7]),b=[11,13]}) end",
      Error "ShapeMismatch" );
    ( "record Row do data:I64[2] end fn main() returns (r:Row) do var p:Row=Row{data=[3,7]} \
       p:=Row{data=compress([true,false],[11,13])} return p end",
      Error "ShapeMismatch" );
    ( "record Row do data:I64[2] end fn main() returns (r:Row) do var p:Row=Row{data=[3,7]} let \
       saved=p p:=Row{data=[11,13]} return saved end",
      Ok "Row{data=[3,7]}" );
    ( "record Row do data:I64[2] end fn make() returns (r:Row) do region local do return \
       Row{data=[3,7]} end end fn main() returns (r:Row) do return make() end",
      Ok "Row{data=[3,7]}" );
    ( "record Row do data:I64[2] end fn make() returns (r:Nat -> Row) do region local do let \
       p=Row{data=[3,7]} return fn(i:Nat)=>p end end fn main() returns (r:I64) do return \
       make()(0).data[1] end",
      Ok "7" );
    ( "record Access do read:Nat -> I64 end fn make() returns (r:Access) do region local do let \
       data=[3,7,11] return Access{read=fn(i:Nat)=>data[i]} end end fn main() returns (r:I64) do \
       return make().read(2) end",
      Ok "11" );
    ( "record Row do data:I64[2] end fn main() returns (r:I64) do let \
       x:Result[Row,String]=Ok(Row{data=[3,7]}) return match x with Ok(row)=>row.data[1] \
       Err(reason)=>0 end end",
      Ok "7" );
    ( "record Row do data:I64[2] end fn main() returns (r:Bool) do return \
       Row{data=[3,7]}==Row{data=[3,7]} end",
      Ok "true" );
    ( "record Row do data:I64[2] end fn main() returns (r:Bool) do let p=Row{data=[3,7]} return \
       forall i in iota(size(p.data)). p.data[i]>=0 end",
      Ok "true" );
    ( "record Cell do value:I64 end fn main() returns (r:Cell) do return \
       foldl(fn(acc:Cell,x:I64)=>Cell{value=acc.value-x},Cell{value=20},[3,7]) end",
      Ok "Cell{value=10}" );
    ( "record Row do data:I64[2] end fn main() returns (r:I64[2]) do var a:I64[2]=[3,7] let \
       p=Row{data=a} borrow splitMut(a,1) as (left,right) do fill(left,99) end return p.data end",
      Ok "[3,7]" );
    ( "record Packet[n:Nat] do data:Nat[n],read:Nat -> Nat[n] end fn main() returns (r:Nat) do let \
       p:Packet[2]=Packet{data=[3,7],read=fn(i:Nat)=>iota(2)} return size(p.read(0)) end",
      Ok "2" );
    ( "record Pair do values:(Nat,Nat) end fn main() returns (r:Nat) do return \
       Pair{values=(3,7)}.values.1 end",
      Ok "7" );
    ( "record Op do apply:Nat -> Nat end fn main() returns (r:Nat) do return \
       Op{apply=fn(i:Nat)=>7}.apply(0) end",
      Ok "7" );
    ( "record Packet[n:Nat] do n:Nat,data:Nat[n] end fn main() returns (r:Packet[2]) do return \
       Packet{n=99,data=[3,7]} end",
      Ok "Packet{n=99,data=[3,7]}" );
    ( "record Packet[n:Nat] do data:Nat[n],attempt:Result[Nat[n],String] end fn main() returns \
       (r:Packet[0]) do return Packet{data=[],attempt=Err(\"empty\")} end",
      Ok "Packet{data=[],attempt=Err(\"empty\")}" );
    ( "record Cell do data:I64[] end fn main() returns (r:Cell) do return \
       Cell{data=reshape([],[7])} end",
      Ok "Cell{data=reshape([],[7])}" );
  ]

let rejected =
  [
    "record Point do x:I64,y:I64 end fn main() returns (r:Point) do return Point{x=3} end";
    "record Point do x:I64,y:I64 end fn main() returns (r:Point) do return Point{x=3,y=7,z=11} end";
    "record Point do x:I64,y:I64 end fn main() returns (r:Point) do return Point{x=3,x=7} end";
    "record Point do x:I64,x:I64 end fn main() returns (r:Unit) do return () end";
    "record A do x:I64 end record B do x:I64 end fn main() returns (r:A) do return B{x=3} end";
    "record A do x:I64 end fn main() returns (r:I64) do return A{x=3}.y end";
    "fn main() returns (r:I64) do return 3.x end";
    "fn main() returns (r:Missing) do return 3 end";
    "record Node do next:Node end fn main() returns (r:Unit) do return () end";
    "record A do b:B end record B do a:A end fn main() returns (r:Unit) do return () end";
    "record A do read:Unit -> A end fn main() returns (r:Unit) do return () end";
    "record Phantom[n:Nat] do x:I64 end fn main() returns (r:Unit) do return () end";
    "record Phantom[n:Nat] do read:Nat[n] -> I64 end fn main() returns (r:Unit) do return () end";
    "record Maybe[n:Nat] do data:Result[Nat[n],String] end fn main() returns (r:Unit) do return () \
     end";
    "record A do x:I64 end record A do y:I64 end fn main() returns (r:Unit) do return () end";
    "record A do x:I64 end fn A() returns (r:Unit) do return () end";
    "record Row do data:I64[2] end fn main() returns (r:Row) do return Row{data=[3]} end";
    "record Packet[n:Nat] do data:Nat[n] end fn main() returns (r:Unit) do let \
     p=Packet{data=[3,7]} return () end";
    "record Access do read:I64 -> I64 end fn main() returns (r:Bool) do let \
     a=Access{read=fn(x:I64)=>x} return a==a end";
    "record A do x:I64 end fn main() returns (r:Unit) do var a:I64[2]=[3,7] borrow splitMut(a,1) \
     as (left,right) do let p=A{x=left} end return () end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith (Printf.sprintf "record case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual = interpreted program in
      ensure (matches expected actual)
        (Printf.sprintf "record interpreter %d: %s" index (describe actual));
      let actual = native program in
      ensure (matches expected actual)
        (Printf.sprintf "record native %d: %s" index (describe actual)))
    cases;
  List.iteri
    (fun index source ->
      let fails =
        try
          ignore (checked source);
          false
        with Diagnostic.Error _ -> true
      in
      ensure fails (Printf.sprintf "record rejection %d" index))
    rejected;
  let budget =
    checked
      "record Data do left:I64[2],right:I64[3] end fn main() returns (r:Data) do return \
       Data{right=[3,4,5],left=[1,2]} end"
    |> Prove.admit
  in
  for elements = 0 to 8 do
    let limits = { Interpret.default_limits with elements } in
    let expected =
      if elements < 7 then Error "ResourceExhausted" else Ok "Data{left=[1,2],right=[3,4,5]}"
    in
    ensure (matches expected (interpreted ~limits budget)) "record interpreter allocation boundary";
    ensure (matches expected (native ~limits budget)) "record native allocation boundary"
  done;
  let proof =
    checked
      "record Point do x:I64,y:I64 end fn copy(p:Point) returns (r:Point) ensures r.x==p.x ensures \
       r.y==p.y do return Point{y=p.y,x=p.x} end fn next(p:Point) returns (r:I64) requires p.x>=0 \
       requires p.x<9223372036854775807 ensures r==p.x+1 do return p.x+1 end"
  in
  ensure (Prove.success (Prove.run proof)) "record field contracts";
  let report = Prove.json proof (Prove.run proof) in
  ensure (Prove.replay proof report) "record proof replay";
  let old =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (name, value) ->
               (name, if name = "rules_version" then `String "l-rules-5" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay proof old)) "old record proof rules were accepted";
  let theorem =
    checked
      "record Point do x:I64,y:I64 end theorem field(): Point{y=7,x=3}.x==3 proof calc \
       Point{y=7,x=3}.x ==3 by reflexivity end end"
  in
  ensure (Prove.success (Prove.run theorem)) "record theorem retyping and projection";
  let wrong =
    checked
      "record Point do x:I64,y:I64 end fn copy(p:Point) returns (r:Point) ensures r.x==p.x do \
       return Point{y=p.x,x=p.y} end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "distinct record fields were equated";
  let invalid_domain =
    checked
      "record Point do x:I64,y:I64 end fn main() returns (r:I64) ensures Point{x=3,y=1/0}.x==3 do \
       return 3 end"
  in
  ensure
    (not (Prove.success (Prove.run invalid_domain)))
    "projection erased another field's division failure";
  let invalid_shape =
    checked
      "record Row do data:I64[2],value:I64 end fn main() returns (r:I64) ensures \
       Row{data=compress([true,false],[3,7]),value=3}.value==3 do return 3 end"
  in
  ensure (not (Prove.success (Prove.run invalid_shape))) "projection erased record shape failure";
  let dimensions =
    checked
      "record Packet[n:Nat] do data:Nat[n] end fn count[n:Nat](p:Packet[n]) returns (r:Nat) \
       requires n==3 ensures r==n do return n end fn main() returns (r:Nat) ensures r==3 do return \
       count(Packet{data=[3,7,11]}) end"
  in
  ignore (Prove.admit dimensions);
  ensure (Prove.success (Prove.run dimensions)) "record dimension contract instantiation";
  let facts = Facts.project proof in
  ensure
    (List.exists
       (fun (fact : Facts.fact) ->
         match (fact.relation, fact.fields) with "Node", [ _; 21 ] -> true | _ -> false)
       facts.facts)
    "record node missing from relational projection";
  let model =
    checked
      "record Block[n:Nat] do first:Nat[n],second:Nat[n],tag:I64 end fn \
       choose[n:Nat](b:Block[n],which:Bool) returns (r:Nat[n]) do if which then return b.first \
       else return b.second end end fn count[n:Nat](b:Block[n]) returns (r:Nat) do return n end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x524543; 2026; 12; 10 |] in
  let vector values =
    Interpret.Vector
      (Array.of_list (List.map (fun n -> Interpret.Num (Syntax.Nat, Z.of_int n)) values))
  in
  for sample = 0 to 399 do
    let n = sample mod 11 in
    let m = if sample mod 3 = 0 then n + 1 else n in
    let first = List.init n (fun _ -> Random.State.int random 101) in
    let second = List.init m (fun _ -> Random.State.int random 101) in
    let block =
      Interpret.Record
        ( "Block",
          [
            ("first", vector first);
            ("second", vector second);
            ("tag", Interpret.Num (Syntax.I64, Z.of_int 7));
          ] )
    in
    let which = sample mod 2 = 0 in
    let arguments = [ block; Interpret.Bool which ] in
    let expected =
      if n <> m then Error "ShapeMismatch"
      else Ok (Interpret.display (vector (if which then first else second)))
    in
    let actual =
      match Interpret.run model ~entry:"choose" arguments with
      | Ok value -> Ok (Interpret.display value)
      | Error failure -> Error failure.message
    in
    ensure (matches expected actual) "independent record dimension and field model"
  done;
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
            "module Shapes export record Point do x:I64,y:I64 end export record Packet[n:Nat] do \
             data:Nat[n] end record Secret do token:I64 end signature fn move(p:Point) returns \
             (r:Point) ensures r.x==p.x ensures r.y==p.y end signature fn copy[n:Nat](p:Packet[n]) \
             returns (r:Packet[n]) end fn move(p:Point) returns (r:Point) do return \
             Point{y=p.y,x=p.x} end fn copy[n:Nat](p:Packet[n]) returns (r:Packet[n]) do return p \
             end";
          write application
            "import \"shapes.l\" as S fn main() returns (r:S::Point) do return \
             S::move(S::Point{y=7,x=3}) end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "exported record contract";
          let admitted = Prove.admit program in
          ensure
            (matches (Ok "Shapes::Point{x=3,y=7}") (interpreted admitted))
            "module record identity";
          ensure (matches (Ok "Shapes::Point{x=3,y=7}") (native admitted)) "native module record";
          let status, output, errors =
            execute "../bin/main.exe"
              [ "run"; application; "--entry"; "S::copy"; "--arg"; "S::Packet{data=[3,7,11]}" ]
          in
          ensure
            (status = Unix.WEXITED 0
            && String.trim output = "Shapes::Packet{data=[3,7,11]}"
            && errors = "")
            ("CLI dimensioned record adapter: " ^ errors);
          write application
            "import \"shapes.l\" as S fn main() returns (r:S::Secret) do return S::Secret{token=3} \
             end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:application);
               false
             with Diagnostic.Error _ -> true)
            "imported private record was visible";
          write library
            "module Shapes record Secret do token:I64 end signature fn expose() returns (r:Secret) \
             end fn expose() returns (r:Secret) do return Secret{token=3} end";
          write application "import \"shapes.l\" as S fn main() returns (r:Unit) do return () end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:application);
               false
             with Diagnostic.Error _ -> true)
            "private record leaked through a function signature";
          write library
            "module Shapes record Secret do token:I64 end export record Public do secret:Secret end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:application);
               false
             with Diagnostic.Error _ -> true)
            "private record leaked through an exported record"));
  Printf.printf "%d record construction, dimension, lifetime, and sanitized native checks passed\n"
    !checks
