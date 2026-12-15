open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"structured-tabulation.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let successful source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (goal : Prove.evidence) ->
        if not (Prove.proved goal) then Printf.eprintf "%s\n%!" goal.goal)
      report.goals;
  ensure (Prove.success report) source;
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-structured-tabulation-" suffix in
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
        ("structured tabulation native: " ^ result ^ errors))

let good =
  [
    "fun pairs[n:Nat](xs:Array[Nat,n]) => (r:Array[(Nat,Nat),n])ensures forall i in iota(n). r[i].0==i \
     and r[i].1==i+7 do return tabulate([n],fun(i:Nat)=>(i,i+7))end";
    "record Row do index:Nat,values:Array[Nat,2]end fun rows[n:Nat](xs:Array[Nat,n]) => (r:Array[Row,n]) \
     ensures forall i in iota(n). r[i].index==i and r[i].values[1]==i+1 do return \
     tabulate([n],fun(i:Nat)=>Row{values=[i,i+1],index=i})end";
    "fun nested[n:Nat](xs:Array[Nat,n]) => (r:Array[Array[Nat,2],n])ensures forall i in iota(n). r[i][0]==i \
     and r[i][1]==i+7 do return tabulate([n],fun(i:Nat)=>[i,i+7])end";
    "fun result[n:Nat](xs:Array[Nat,n]) => (r:Array[Result[Nat,String],n])ensures forall i in iota(n). \
     match r[i]with Ok(value)=>value==i+7 Err(message)=>false end do return \
     tabulate([n],fun(i:Nat)=>Ok(i+7))end";
    "type Item=Missing|Value(Nat)fun variants[n:Nat](xs:Array[Nat,n]) => (r:Array[Item,n])ensures \
     forall i in iota(n). match r[i]with Missing=>false Value(value)=>value==i+7 end do return \
     tabulate([n],fun(i:Nat)=>Value(i+7))end";
    "record Row do values:Array[Nat,2]end fun shapes()ensures \
     tabulate([2],fun(i:Nat)=>Row{values=take(2,[3,7,11])})[0].values==[3,7]do end";
    "fun active() => (r:Array[Result[Array[Nat,2],String],2])ensures match r[0]with \
     Ok(value)=>value==[3,7] Err(message)=>false end do return tabulate([2],fun(i:Nat)=> (if i==0 \
     then Ok(take(2,[3,7,11]))else Err(\"unused\")end))end";
    "fun zero()ensures tabulate([],fun(i:())=>(7,11))[()].1==11 do end";
    "fun empty()ensures size(tabulate([0,3],fun(i:(Nat,Nat))=>(7,1/0)))==0 do end";
    "fun empty()ensures size(tabulate([2,0],fun(i:(Nat,Nat))=>(7,1/0)))==0 do end";
    "fun empty()ensures size(tabulate([2,3,0],fun(i:(Nat,Nat,Nat))=>(7,1/0)))==0 do end";
    "record Row do values:Array[Nat,2]end fun emptyShape()ensures size(tabulate([0],fun(i:Nat)=> \
     Row{values=take(1,[3,7])}))==0 do end";
    "record Row do values:Array[Array[Nat,2],1]end fun nestedShape()ensures \
     tabulate([2],fun(i:Nat)=>Row{values=[take(2,[3,7,11])]})[0].values[0]==[3,7]do end";
    "type Entry=Value(Array[Nat,2])fun sumShape()ensures match tabulate([2],fun(i:Nat)=> \
     Value(take(2,[3,7,11])))[0]with Value(value)=>value==[3,7]end do end";
    "fun zero()ensures tabulate([],fun(i:())=>[7,11])[()][1]==11 do end";
    "record Row[n:Nat]do values:Array[Nat,n]end fun rows[n:Nat](xs:Array[Nat,n]) => (r:Array[Row[n],2]) \
     ensures r[0].values==xs do return tabulate([2],fun(i:Nat)=>Row{values=take(n,xs)})end";
  ]

let bad =
  [
    "fun wrong()ensures tabulate([2],fun(i:Nat)=>(i,i+7))[1].1==7 do end";
    "fun eager()ensures tabulate([2],fun(i:Nat)=>(7,1/0))[0].0==7 do end";
    "record Row do first:I64,second:I64 end fun eager()ensures \
     tabulate([2],fun(i:Nat)=>Row{first=7,second=1/0})[0].first==7 do end";
    "fun overflow()ensures tabulate([2],fun(i:Nat)=>(7,9223372036854775807+1))[0].0==7 do end";
    "fun later()ensures tabulate([3],fun(i:Nat)=>(7,if i==2 then 1/0 else 11 end))[0].0==7 do end";
    "fun zero()ensures tabulate([],fun(i:())=>(7,1/0))[()].0==7 do end";
    "record Row do values:Array[Nat,2]end fun hidden()ensures size(tabulate([2],fun(i:Nat)=> \
     Row{values=take(1,[3,7])}))==2 do end";
    "fun outside()ensures tabulate([2,3],fun(i:(Nat,Nat))=>(i.0,i.1))[0,3].0==0 do end";
    "fun outside()ensures tabulate([2,3],fun(i:(Nat,Nat))=>(i.0,i.1))[2,0].1==0 do end";
    "fun nested()ensures tabulate([2],fun(i:Nat)=>[i,i+7])[0][2]==7 do end";
    "record Row do values:Array[Array[Nat,2],1]end fun nestedShape()ensures size(tabulate([2],fun(i:Nat)=> \
     Row{values=[take(1,[3,7])]}))==2 do end";
    "type Entry=Value(Array[Nat,2])fun sumShape()ensures size(tabulate([2],fun(i:Nat)=> \
     Value(take(1,[3,7]))))==2 do end";
    "record Row do values:Array[Nat,2]end fun hiddenCell()ensures tabulate([3],fun(i:Nat)=> \
     Row{values=take(if i==2 then 1 else 2 end,[3,7])})[0].values==[3,7]do end";
    "record Row do values:Array[Nat,0]end fun eagerEmptyCell()ensures size(tabulate([2],fun(i:Nat)=> \
     Row{values=take(0,[1/0])}))==2 do end";
  ]

let models () =
  let program =
    successful
      "record Cell do row:Nat,column:Nat,values:Array[Nat,2]end fun grid[m:Nat,n:Nat](xs:Array[Nat,m,n]) \
       => (r:Array[Cell,m,n])ensures forall i in iota(m).forall j in iota(n). r[i,j].row==i \
       and r[i,j].column==j and r[i,j].values==[i,j]do return \
       tabulate([m,n],fun(i:(Nat,Nat))=>Cell{column=i.1,values=[i.0,i.1],row=i.0})end"
  in
  for rows = 0 to 4 do
    for columns = 0 to 4 do
      let contents = ref [] in
      for row = 0 to rows - 1 do
        for column = 0 to columns - 1 do
          let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
          contents :=
            Interpret.Record
              ( "Cell",
                [
                  ("row", nat row);
                  ("column", nat column);
                  ("values", Interpret.Vector [| nat row; nat column |]);
                ] )
            :: !contents
        done
      done;
      let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
      ensure
        (Interpret.run program ~entry:"grid"
           [ Interpret.Matrix ([ rows; columns ], Array.make (rows * columns) (nat 0)) ]
        = Ok (Interpret.Matrix ([ rows; columns ], Array.of_list (List.rev !contents))))
        "record grid differs from independent nested-loop model"
    done
  done

let () =
  List.iter (fun source -> ignore (successful source)) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  models ();
  let program =
    L_language.Modules.load ~file:"../examples/structured_tabulation.l" |> Elaborate.check
  in
  let report = Prove.run program in
  ensure (Prove.success report) "modular structured grid";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "structured grid replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-50" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old structured tabulation rules replayed";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         List.mem "trusted fixed-rank tabulation rules" goal.dependencies)
       report.goals)
    "tabulation dependency missing";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "main" && List.mem "contract:StructuredGrid::grid" goal.dependencies)
       report.goals)
    "structured grid public contract dependency missing";
  let admitted = Prove.admit program in
  let expected =
    "reshape([2,3],[StructuredGrid::Cell{row=0,column=0,coordinates=[0,0]},StructuredGrid::Cell{row=0,column=1,coordinates=[0,1]},StructuredGrid::Cell{row=0,column=2,coordinates=[0,2]},StructuredGrid::Cell{row=1,column=0,coordinates=[1,0]},StructuredGrid::Cell{row=1,column=1,coordinates=[1,1]},StructuredGrid::Cell{row=1,column=2,coordinates=[1,2]}])"
  in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = expected
    | _ -> false)
    "structured grid interpreter";
  native admitted (Ok expected);
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      ensure
        (match (Interpret.run admitted ~entry:"main" [], expected) with
        | Ok value, Ok expected -> Interpret.display value = expected
        | Error error, Error prefix -> String.starts_with ~prefix error.message
        | _ -> false)
        "structured tabulation interpreter boundary";
      native admitted expected)
    [
      ( "fun main() => (r:Array[(I64,I64),2])do return tabulate([2],fun(i:Nat)=>(7,11))end",
        Ok "[(7,11),(7,11)]" );
      ( "fun main() => (r:Array[(I64,I64),2,0])do return \
         tabulate([2,0],fun(i:(Nat,Nat))=>(7,1/0))end",
        Ok "reshape([2,0],[])" );
      ( "fun main() => (r:Array[(I64,I64)])do return tabulate([],fun(i:())=>(7,1/0))end",
        Error "DivisionByZero" );
      ( "record Row do values:Array[Nat,2]end fun main() => (r:Array[Row,2])do return \
         tabulate([2],fun(i:Nat)=>Row{values=take(1,[3,7])})end",
        Error "ShapeMismatch" );
      ( "fun main() => (r:Array[(I64,I64),3])do return tabulate([3],fun(i:Nat)=>(7,if i==2 then \
         1/0 else 11 end))end",
        Error "DivisionByZero" );
      ( "fun main() => (r:Array[Array[Nat,2],2])do return tabulate([2],fun(i:Nat)=>[i,i+7])end",
        Ok "[[0,7],[1,8]]" );
    ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fun main()do have tabulate([2],fun(i:Nat)=>(7,1/0))[0].0==7 by arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "structured tabulation admission differs by CLI mode")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d structured tabulation, shape, domain, model, replay, and native checks passed\n"
    !checks
