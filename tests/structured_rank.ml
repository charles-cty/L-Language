open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"structured-rank.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let successful program =
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (goal : Prove.evidence) ->
        if not (Prove.proved goal) then Printf.eprintf "%s: %s\n%!" goal.subject goal.goal)
      report.goals;
  ensure (Prove.success report) "structured rank proof";
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-structured-rank-" suffix in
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
        (match expected with
        | Ok value -> status = Unix.WEXITED 0 && result = value && errors = ""
        | Error prefix ->
            status = Unix.WEXITED 2 && result = "" && String.starts_with ~prefix errors)
        ("structured rank native: " ^ errors))

let good =
  [
    "fun pair[n:Nat](xs:Array[Integer,n]) => (r:Array[(Integer,Integer),n])ensures \
     r==tabulate([n],fun(i:Nat)=>(xs[i],xs[i]+7))do return rank(fun(x:Integer)=>(x,x+7),0)(xs)end";
    "record Point do x:Integer,y:Integer end fun \
     copy[n:Nat](xs:Array[Point,n]) => (r:Array[Point,n]) ensures r==xs do return \
     rank(fun(p:Point)=>Point{y=p.y,x=p.x},0)(xs)end";
    "fun copy[n:Nat](xs:Array[(Integer,Integer),n]) => (r:Array[(Integer,Integer),n])ensures \
     r==xs do return rank(fun(p:(Integer,Integer))=>(p.0,p.1),0)(xs)end";
    "fun box[n:Nat](xs:Array[Integer,n]) => (r:Array[Result[Integer,Bool],n])ensures forall i in \
     iota(n). match r[i]with Ok(value)=>value==xs[i] Err(error)=>false end do return \
     rank(fun(x:Integer)=>Ok(x),0)(xs)end";
    "type Item=Missing|Value(Integer)fun box[n:Nat](xs:Array[Integer,n]) => (r:Array[Item,n])ensures \
     forall i in iota(n). match r[i]with Missing=>false Value(value)=>value==xs[i]end do return \
     rank(fun(x:Integer)=>Value(x),0)(xs)end";
    "record Point do x:Integer,y:Integer end fun scalar(p:Point,x:Integer) => (r:Point) ensures \
     r==Point{x=p.x+x,y=p.y}do return \
     rank(fun(a:Point,b:Integer)=>Point{x=a.x+b,y=a.y},(0,0))(p,x)end";
    "record Row do count:Nat,values:Array[Integer,2]end fun \
     rows[m:Nat](xs:Array[Integer,m,2]) => (r:Array[Row,m]) ensures forall i in iota(m).r[i].count==2 \
     and r[i].values[0]==xs[i,0]and r[i].values[1]==xs[i,1] do return \
     rank(fun(row:Array[Integer,2])=>Row{count=size(row),values=row},1)(xs)end";
    "record Row do values:Array[Integer,2]end fun \
     pair[m:Nat](xs:Array[Integer,m,2],ys:Array[Integer,m,2]) => (r:Array[Row,m]) ensures forall i in \
     iota(m).forall j in iota(2).r[i].values[j]==xs[i,j]+ys[i,j]do return \
     rank(fun(x:Array[Integer,2],y:Array[Integer,2])=>Row{values=x+y},(1,1))(xs,ys)end";
    "fun zero(xs:Array[Integer]) => (r:(Integer,Integer))ensures r==(xs[()],7)do return \
     rank(fun(x:Integer)=>(x,7),0)(xs)end";
    "record Row do values:Array[I64,0]end fun empty(xs:Array[I64,0])ensures \
     size(rank(fun(x:I64)=>Row{values=take(0,[1/0])},0)(xs))==0 do end";
    "record Point do x:Integer,y:Integer end fun \
     two[n:Nat](xs:Array[Integer,n]) => (r:Array[Point,n,2]) ensures forall i in \
     iota(n).r[i,1].x==xs[i]and r[i,1].y==7 do return \
     rank(fun(x:Integer)=>[Point{x=x,y=3},Point{x=x,y=7}],0)(xs)end";
    "record Point do x:Integer,y:Integer end fun replicate[n:Nat](xs:Array[Integer,n],point:Point) \
     => (r:Array[Point,n])ensures \
     r==tabulate([n],fun(i:Nat)=>Point{x=xs[i]+point.x,y=point.y})do return \
     rank(fun(x:Integer,p:Point)=>Point{x=x+p.x,y=p.y},(0,0))(xs,point)end";
    "fun scalar(x:I64) => (r:Result[I64,String])ensures r==Ok(x)do return \
     rank(fun(v:I64)=>Ok(v),0)(x)end";
    "record Empty do end fun empty[n:Nat](xs:Array[Nat,n]) => (r:Array[Empty,n])ensures \
     r==tabulate([n],fun(i:Nat)=>Empty{})do return rank(fun(v:Nat)=>Empty{},0)(xs)end";
    "record Row do values:Array[Nat,2]end fun nested(xs:Array[Bytes,2])requires forall i in \
     iota(2).size(xs[i])==2 ensures size(rank(fun(v:Array[Nat,2])=>Row{values=v},0)(xs))==2 do end";
    "record Row do values:Array[I64,0]end fun emptyCells(xs:Array[I64,2,0]) => (r:Array[Row,2])ensures \
     forall i in iota(2).size(r[i].values)==0 do return rank(fun(v:Array[I64,0])=>Row{values=v},1)(xs)end";
  ]

let bad =
  [
    "record Point do x:Integer,y:Integer end fun \
     copy[n:Nat](xs:Array[Point,n]) => (r:Array[Point,n]) ensures r==xs do return \
     rank(fun(p:Point)=>Point{x=p.y,y=p.x},0)(xs)end";
    "fun wrong[n:Nat](xs:Array[Integer,n]) => (r:Array[(Integer,Integer),n])ensures \
     r==tabulate([n],fun(i:Nat)=>(xs[i],xs[i]+8))do return rank(fun(x:Integer)=>(x,x+7),0)(xs)end";
    "fun eager(xs:Array[I64,2])ensures rank(fun(x:I64)=>(x,1/0),0)(xs)==rank(fun(x:I64)=>(x,1/0),0)(xs)do \
     end";
    "record Row do values:Array[I64,0]end fun eager(xs:Array[I64,2])ensures \
     size(rank(fun(x:I64)=>Row{values=take(0,[1/0])},0)(xs))==2 do end";
    "record Row do values:Array[Nat,2]end fun hidden(xs:Array[Nat,2])ensures \
     size(rank(fun(x:Nat)=>Row{values=take(1,[3,7])},0)(xs))==2 do end";
    "fun frames[m:Nat,n:Nat](xs:Array[Integer,m],ys:Array[Integer,n])ensures \
     size(rank(fun(x:Integer,y:Integer)=>(x,y),(0,0))(xs,ys))==2 do end";
    "fun overflow(xs:Array[I64,2])ensures rank(fun(x:I64)=>(x,(x+1)-1),0)(xs)== \
     rank(fun(x:I64)=>(x,x),0)(xs)do end";
    "fun zero(xs:Array[I64])ensures rank(fun(x:I64)=>(x,1/0),0)(xs)==rank(fun(x:I64)=>(x,1/0),0)(xs)do end";
    "record Row do values:Array[Nat,2]end fun hidden(xs:Array[Bytes,2])ensures \
     size(rank(fun(v:Array[Nat,2])=>Row{values=v},0)(xs))==2 do end";
    "record Row do values:Array[I64,0]end fun eager(xs:Array[I64,2,0])ensures \
     size(rank(fun(v:Array[I64,0])=>Row{values=v/(1/0)},1)(xs))==2 do end";
    "record Point do x:I64,y:I64 end fun eager()ensures \
     size(rank(fun(v:I64)=>Point{x=v,y=7},0)([3,1/0]))==2 do end";
  ]

let models () =
  let admitted =
    successful
      (checked
         "record Row do count:Nat,data:Array[Integer,3]end fun \
          rows[m:Nat](xs:Array[Integer,m,3]) => (r:Array[Row,m]) ensures forall i in iota(m).forall j \
          in iota(3).r[i].data[j]==xs[i,j]do return \
          rank(fun(x:Array[Integer,3])=>Row{count=size(x),data=x},1)(xs)end")
  in
  for count = 0 to 8 do
    let number n = Interpret.Num (Syntax.Integer, Z.of_int n) in
    let values = Array.init (count * 3) (fun i -> number ((i * 7) - 19)) in
    let expected =
      Array.init count (fun row ->
          Interpret.Record
            ( "Row",
              [
                ("count", Interpret.Num (Syntax.Nat, Z.of_int 3));
                ("data", Interpret.Vector (Array.sub values (row * 3) 3));
              ] ))
    in
    ensure
      (Interpret.run admitted ~entry:"rows" [ Interpret.Matrix ([ count; 3 ], values) ]
      = Ok (Interpret.Vector expected))
      "structured rank differs from independent row partition model"
  done

let rectangular_models () =
  let admitted =
    successful
      (checked
         "record Row[n:Nat]do count:Nat,data:Array[Integer,n]end fun rows[m:Nat,n:Nat](xs:Array[Integer,m,n]) \
          => (r:Array[Row[n],m])ensures forall i in iota(m).r[i].count==n ensures forall i in \
          iota(m).forall j in iota(n).r[i].data[j]==xs[i,j]do return \
          rank(fun(x:Array[Integer,n])=>Row{count=size(x),data=x},1)(xs)end")
  in
  for rows = 0 to 5 do
    for width = 0 to 4 do
      let number n = Interpret.Num (Syntax.Integer, Z.of_int n) in
      let input = Array.init (rows * width) (fun position -> number ((position * 11) - 23)) in
      let expected =
        Array.init rows (fun row ->
            Interpret.Record
              ( "Row",
                [
                  ("count", Interpret.Num (Syntax.Nat, Z.of_int width));
                  ("data", Interpret.Vector (Array.sub input (row * width) width));
                ] ))
      in
      ensure
        (Interpret.run admitted ~entry:"rows" [ Interpret.Matrix ([ rows; width ], input) ]
        = Ok (Interpret.Vector expected))
        "rank cell fields differ from independent rectangular model"
    done
  done

let () =
  List.iter (fun source -> ignore (successful (checked source))) good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source)
    bad;
  models ();
  rectangular_models ();
  let program = L_language.Modules.load ~file:"../examples/structured_rank.l" |> Elaborate.check in
  let admitted = successful program in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "structured rank replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-52" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old structured rank rules replayed";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "paired"
         && List.mem "theorem:StructuredRankLaws::pairValues" goal.dependencies
         && List.mem "trusted rank cell rules" goal.dependencies)
       report.goals)
    "structured rank imported dependencies";
  let expected = "[Row{count=3,data=[3,7,11]},Row{count=3,data=[13,17,19]}]" in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = expected
    | _ -> false)
    "structured rank example interpreter";
  native admitted (Ok expected);
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      ensure
        (match (Interpret.run admitted ~entry:"main" [], expected) with
        | Ok value, Ok expected -> Interpret.display value = expected
        | Error error, Error prefix -> String.starts_with ~prefix error.message
        | _ -> false)
        "structured rank interpreter boundary";
      native admitted expected)
    [
      ( "fun main() => (r:Array[(I64,I64),2])do return rank(fun(x:I64)=>(x,7),0)([3,11])end",
        Ok "[(3,7),(11,7)]" );
      ( "record Row do values:Array[I64,0]end fun main() => (r:Array[Row,0])do return \
         rank(fun(x:I64)=>Row{values=take(0,[1/0])},0)([])end",
        Ok "[]" );
      ( "record Row do values:Array[I64,0]end fun main() => (r:Array[Row,2])do return \
         rank(fun(x:I64)=>Row{values=take(0,[1/0])},0)([3,7])end",
        Error "DivisionByZero" );
      ( "fun main() => (r:(I64,I64))do return rank(fun(x:I64)=>(x,7),0)(reshape([],[3]))end",
        Ok "(3,7)" );
      ( "fun main() => (r:Array[(I64,I64),2])do return rank(fun(x:I64)=>(x,if x==7 then 1/0 else \
         11 end),0)([3,7])end",
        Error "DivisionByZero" );
      ( "fun main() => (r:Array[Result[I64,String],2])do return rank(fun(x:I64)=>Ok(x),0)([3,7])end",
        Ok "[Ok(3),Ok(7)]" );
      ( "type Item=Missing|Value(I64)fun main() => (r:Array[Item,2])do return \
         rank(fun(x:I64)=>Value(x),0)([3,7])end",
        Ok "[Value(3),Value(7)]" );
      ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,2,2])do return \
         rank(fun(x:I64)=>[Point{x=x,y=3},Point{x=x,y=7}],0)([11,13])end",
        Ok "reshape([2,2],[Point{x=11,y=3},Point{x=11,y=7},Point{x=13,y=3},Point{x=13,y=7}])" );
      ( "record Row do values:Array[I64,0]end fun main() => (r:Array[Row,2])do return \
         rank(fun(x:Array[I64,0])=>Row{values=x},1)(reshape([2,0],[]))end",
        Ok "[Row{values=[]},Row{values=[]}]" );
    ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fun main()do have \
             rank(fun(x:I64)=>(x,1/0),0)([3,7])==rank(fun(x:I64)=>(x,1/0),0)([3,7])by arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "structured rank undefined claim admitted by CLI")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d structured rank, cell, shape, domain, model, replay, and native checks passed\n"
    !checks
