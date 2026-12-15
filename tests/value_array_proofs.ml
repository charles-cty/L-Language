open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"value-array-proofs.l" source

let successful program =
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (goal : Prove.evidence) ->
        if not (Prove.proved goal) then Printf.eprintf "%s: %s\n%!" goal.subject goal.goal)
      report.goals;
  ensure (Prove.success report) "value-array proof failed";
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-value-array-proofs-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
          and stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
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
          (status, String.trim (read output), String.trim (read errors))))

let native admitted expected =
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = expected && errors = "")
        ("value-array native: " ^ errors))

let good =
  [
    "record Point do x:Integer,y:Integer end fun rebuild[n:Nat](xs:Array[Point,n])ensures \
     map(fun(p:Point)=>Point{y=p.y,x=p.x},xs)==xs do end";
    "fun rebuild[n:Nat](xs:Array[(Integer,Integer),n])ensures \
     map(fun(p:(Integer,Integer))=>(p.0,p.1),xs)==xs do end";
    "fun nested[n:Nat](xs:Array[Array[Integer,2],n])ensures map(fun(p:Array[Integer,2])=>p+0,xs)==xs do end";
    "record Box do item:(Integer,Integer)end fun nested[n:Nat](xs:Array[Box,n])ensures \
     map(fun(p:Box)=>Box{item=(p.item.0,p.item.1)},xs)==xs do end";
    "fun result[n:Nat](xs:Array[Result[Integer,Bool],n]) => (r:Array[Result[Integer,Bool],n]) \
     ensures r==xs do return map(fun(x:Result[Integer,Bool])=>match x with \
     Ok(v)=>Ok(v)Err(e)=>Err(e)end,xs)end";
    "type Item=Missing|Value(Integer)fun variant[n:Nat](xs:Array[Item,n])ensures \
     map(fun(x:Item)=>match x with Missing=>Missing Value(v)=>Value(v)end,xs)==xs do end";
    "record Point do x:Integer,y:Integer end fun point(p:Point)ensures Point{x=p.x,y=p.y}==p do end";
    "fun pair(p:(Integer,Integer))ensures (p.0,p.1)==p do end";
    "record Empty do end fun identity[n:Nat](xs:Array[Empty,n])ensures \
     map(fun(p:Empty)=>Empty{},xs)==xs do end";
    "record Point do x:Integer,y:Integer end fun matrix[m:Nat,n:Nat](xs:Array[Point,m,n])ensures \
     tabulate([m,n],fun(i:(Nat,Nat))=>Point{x=xs[i.0,i.1].x,y=xs[i.0,i.1].y})==xs do end";
    "fun zero(xs:Array[(Integer,Integer)])ensures tabulate([],fun(i:())=>(xs[()].0,xs[()].1))==xs \
     do end";
    "record Point do x:Integer,y:Integer end fun empty(xs:Array[Point,0,3])ensures \
     tabulate([0,3],fun(i:(Nat,Nat))=>Point{x=0,y=0})==xs do end";
    "record Point do x:I64,y:I64 end fun bounds[n:Nat](xs:Array[Point,n])ensures forall i in \
     iota(n). xs[i].x<=9223372036854775807 do end";
    "record Point do x:Integer,y:Integer end fun fields(p:Point,q:Point)requires p==q ensures \
     p.x==q.x and p.y==q.y do end";
    "record Point do x:Integer,y:Integer end fun fields[n:Nat](xs:Array[Point,n],ys:Array[Point,n]) \
     requires xs==ys ensures forall i in iota(n). xs[i].x==ys[i].x do end";
    "fun emptyRecord()ensures [()][0]==()do end";
  ]

let bad =
  [
    "record Point do x:Integer,y:Integer end fun changed[n:Nat](xs:Array[Point,n])ensures \
     map(fun(p:Point)=>Point{x=p.x+1,y=p.y},xs)==xs do end";
    "record Point do x:Integer,y:Integer end fun swapped[n:Nat](xs:Array[Point,n])ensures \
     map(fun(p:Point)=>Point{x=p.y,y=p.x},xs)==xs do end";
    "fun swapped[n:Nat](xs:Array[(Integer,Integer),n])ensures \
     map(fun(p:(Integer,Integer))=>(p.1,p.0),xs)==xs do end";
    "fun changed[n:Nat](xs:Array[Array[Integer,2],n])ensures map(fun(p:Array[Integer,2])=>p+1,xs)==xs do end";
    "record Point do x:Integer,y:Integer end fun shape(xs:Array[Point,0,2],ys:Array[Point,0,3]) \
     ensures xs==ys do end";
    "record Point do x:Integer,y:Integer end fun later(xs:Array[Point,2])ensures xs[0].x==xs[1].x \
     do end";
    "record Point do x:Integer,y:Integer end fun array(xs:Array[Point,2],ys:Array[Point,2])ensures \
     xs[0].x==ys[0].x do end";
    "record Point do x:Integer,y:Integer end fun fields(p:Point)ensures p.x==p.y do end";
    "record Point do x:Integer,y:Integer end fun eager()ensures \
     tabulate([2],fun(i:Nat)=>Point{x=0,y=toInteger(1)/toInteger(0)})== \
     tabulate([2],fun(i:Nat)=>Point{x=0,y=toInteger(1)/toInteger(0)})do end";
    "record Box do contents:Array[Integer,2]end fun nested(xs:Array[Box,1],ys:Array[Box,1])ensures xs==ys \
     do end";
    "fun nested(xs:Array[Bytes,1],ys:Array[Bytes,1])ensures xs==ys do end";
    "record Empty do end fun shape(xs:Array[Empty,0,2],ys:Array[Empty,0,3])ensures xs==ys do end";
    "record Point do x:I64,y:I64 end fun eager()ensures \
     [Point{x=7,y=9223372036854775807+1}]==[Point{x=7,y=9223372036854775807+1}]do end";
  ]

let independent_models () =
  let source =
    "record Point do x:Integer,y:Integer end fun transform[n:Nat](xs:Array[Point,n]) \
     => (r:Array[Point,n])ensures r==map(fun(p:Point)=>Point{x=(p.x+3)*2,y=p.y},xs)do return \
     map(fun(p:Point)=>Point{x=p.x*2,y=p.y},map(fun(p:Point)=>Point{x=p.x+3,y=p.y},xs))end"
  in
  let program = checked source |> successful in
  let random = Random.State.make [| 0x56414c; 52 |] in
  let number n = Interpret.Num (Syntax.Integer, Z.of_int n) in
  let point x y = Interpret.Record ("Point", [ ("x", number x); ("y", number y) ]) in
  for sample = 0 to 127 do
    let values =
      List.init (sample mod 9) (fun _ ->
          (Random.State.int random 31 - 15, Random.State.int random 29 - 14))
    in
    let input = Interpret.Vector (Array.of_list (List.map (fun (x, y) -> point x y) values)) in
    let expected =
      Interpret.Vector (Array.of_list (List.map (fun (x, y) -> point ((x + 3) * 2) y) values))
    in
    ensure
      (Interpret.run program ~entry:"transform" [ input ] = Ok expected)
      "record map differs from independent affine model"
  done

let () =
  List.iter (fun source -> ignore (successful (checked source))) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  independent_models ();
  let program =
    L_language.Modules.load ~file:"../examples/value_array_proofs.l" |> Elaborate.check
  in
  let admitted = successful program in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "value-array replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-51" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old value-array rules replayed";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "identity" && List.mem "theorem:ValueArrayLaws::rebuild" goal.dependencies)
       report.goals)
    "imported value-array law dependency missing";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         List.mem "trusted value structure and array extensionality rules" goal.dependencies)
       report.goals)
    "value structure dependency missing";
  let expected = "[Sample{x=3,y=7},Sample{x=11,y=13}]" in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = expected
    | _ -> false)
    "value-array example interpreter";
  native admitted expected;
  List.iter
    (fun (source, expected) ->
      let admitted = successful (checked source) in
      ensure
        (match Interpret.run admitted ~entry:"main" [] with
        | Ok value -> Interpret.display value = expected
        | _ -> false)
        "structured equality native model";
      native admitted expected)
    [
      ( "fun rebuild[n:Nat](xs:Array[Result[I64,Bool],n]) => (r:Array[Result[I64,Bool],n]) \
         ensures r==xs do return map(fun(x:Result[I64,Bool])=>match x with \
         Ok(v)=>Ok(v)Err(e)=>Err(e)end,xs)end fun main() => (r:Array[Result[I64,Bool],3])do \
         return rebuild([Ok(3),Err(true),Ok(7)])end",
        "[Ok(3),Err(true),Ok(7)]" );
      ( "type Item=Missing|Value(I64)fun rebuild[n:Nat](xs:Array[Item,n]) => (r:Array[Item,n]) \
         ensures r==xs do return map(fun(x:Item)=>match x with Missing=>Missing \
         Value(v)=>Value(v)end,xs)end fun main() => (r:Array[Item,3])do return \
         rebuild([Value(3),Missing,Value(7)])end",
        "[Value(3),Missing,Value(7)]" );
      ( "record Empty do end fun rebuild[n:Nat](xs:Array[Empty,n]) => (r:Array[Empty,n])ensures \
         r==xs do return map(fun(x:Empty)=>Empty{},xs)end fun main() => (r:Array[Empty,2])do \
         return rebuild([Empty{},Empty{}])end",
        "[Empty{},Empty{}]" );
      ( "fun rebuild[n:Nat](xs:Array[Array[I64,2],n]) => (r:Array[Array[I64,2],n])ensures r==xs do return \
         map(fun(x:Array[I64,2])=>x,xs)end fun main() => (r:Array[Array[I64,2],2])do return \
         rebuild([[3,7],[11,13]])end",
        "[[3,7],[11,13]]" );
    ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "record Point do x:Integer,y:Integer end fun main()do let a=[Point{x=3,y=7}] have \
             map(fun(p:Point)=>Point{x=p.y,y=p.x},a)==a by arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "false structural equality admitted by CLI")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d value-array extensionality, map, model, replay, and native checks passed\n"
    !checks
