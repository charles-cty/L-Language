open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"callback-tabulation.l" source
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
  ensure (Prove.success report) "callback tabulation proof";
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-callback-tabulation-" suffix in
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
        | Ok expected -> status = Unix.WEXITED 0 && result = expected && errors = ""
        | Error prefix ->
            status = Unix.WEXITED 2 && result = "" && String.starts_with ~prefix errors)
        ("callback tabulation native: " ^ errors))

let good =
  [
    "fun collect[n:Nat](xs:Array[Nat,n],f:fn(Nat)->Nat) => (r:Array[Nat,n])requires forall i in iota(n). \
     f(i)==i+7 ensures forall i in iota(n).r[i]==i+7 do return tabulate([n],f)end";
    "fun bound[n:Nat](xs:Array[Nat,n],f:fn(Nat)->Nat)requires forall i in iota(n).f(i)>=i+3 ensures forall i \
     in iota(n).tabulate([n],f)[i]>=i+3 do end";
    "fun direct(f:fn(Nat)->Bool)requires forall i in iota(2).f(i)==(i==0)ensures \
     tabulate([2],f)==[true,false]do end";
    "fun empty(f:fn(Nat)->Nat)ensures size(tabulate([0],f))==0 do end";
    "fun empty(f:fn((Nat,Nat))->Nat)ensures size(tabulate([2,0],f))==0 ensures \
     size(tabulate([0,3],f))==0 do end";
    "fun singleton(f:fn(())->I64)requires f(())==7 ensures tabulate([],f)[()]==7 do end";
    "fun saved[n:Nat](xs:Array[Nat,n]) => (r:Array[Nat,n])ensures forall i in iota(n).r[i]==i+7 do let \
     f=fun(i:Nat)=>i+7 return tabulate([n],f)end";
    "fun main() => (r:Array[Nat,2])ensures r==[7,8]do let fs=[fun(i:Nat)=>i+7] have \
     tabulate([2],fs[0])==[7,8]by arithmetic return tabulate([2],fs[0])end";
    "record Box do callback:fn(Nat)->Nat end fun main() => (r:Array[Nat,2])ensures r==[7,8]do let \
     box=Box{callback=fun(i:Nat)=>i+7} have tabulate([2],box.callback)==[7,8]by arithmetic return \
     tabulate([2],box.callback)end";
    "fun main() => (r:Array[Nat,2])ensures r==[7,8]do let factory=fun()=>fun(i:Nat)=>i+7 have \
     tabulate([2],factory())==[7,8]by arithmetic return tabulate([2],factory())end";
    "fun pair(f:fn(Nat)->(Nat,Nat))requires forall i in iota(2).f(i)==(i*8+3,i*6+7)ensures \
     tabulate([2],f)==[(3,7),(11,13)]do end";
    "record Cell do index:Nat,data:Array[Nat,2]end fun cells(f:fn(Nat)->Cell)requires forall i in iota(2). \
     f(i)==Cell{index=i,data=[i,i+7]}ensures forall i in iota(2).tabulate([2],f)[i].index==i and \
     tabulate([2],f)[i].data==[i,i+7]do end";
    "fun nested(f:fn(Nat)->Array[Nat,2])requires forall i in iota(2).f(i)==iota(2)ensures \
     tabulate([2],f)==[iota(2),iota(2)]do end";
    "fun shapes(f:fn(Nat)->Bytes)requires forall i in iota(2).size(f(i))==2 ensures forall i in \
     iota(2).size(tabulate([2],f)[i])==2 do end";
    "fun first(f:fn(Nat)->Nat)requires exists i in iota(2).f(i)==7 ensures tabulate([1],f)[0]==f(0)do \
     end";
    "fun main() => (r:Array[Nat,2])ensures r==[11,12]do var f:fn(Nat)->Nat=fun(i:Nat)=>i+7 have \
     tabulate([2],f)==[7,8]by arithmetic f:=fun(i:Nat)=>i+11 return tabulate([2],f)end";
    "fun congruence(f:fn((Nat,Nat))->Nat,a:Nat,b:Nat)requires a==b requires f((a,7))==11 ensures \
     f((b,7))==11 do end";
    "fun emptyShape()do let f=fun(i:Nat)=>iota(2)/0 have size(tabulate([0],f))==0 by arithmetic end";
    "fun gather()ensures [3,7,11][[2,0]][1]==3 do end";
    "fun gather()ensures size([iota(2),iota(2)][[0]])==1 do end";
  ]

let bad =
  [
    "fun guarded(f:fn((Nat,Nat))->Nat)requires forall i in iota(3).forall j in iota(i).f((i,j))==7 \
     ensures tabulate([3,3],f)[0,0]==7 do end";
    "fun swapped(f:fn((Nat,Nat))->Nat)requires forall i in iota(2).forall j in iota(2). \
     f((i,j))==i*7+j ensures forall i in iota(2).forall j in iota(2). \
     tabulate([2,2],f)[i,j]==j*7+i do end";
    "fun missing(f:fn(Nat)->Nat)ensures tabulate([2],f)[0]==7 do end";
    "fun eager()do let callbacks=[fun(i:Nat)=>7] have size(tabulate([0],callbacks[1]))==0 by \
     arithmetic end";
    "fun later(f:fn(Nat)->Nat)requires f(0)==7 ensures tabulate([2],f)[0]==7 do end";
    "fun wrong(f:fn(Nat)->Nat)requires f(0)==7 requires f(1)==11 ensures tabulate([2],f)==[7,12]do end";
    "fun outside(f:fn(Nat)->Nat)requires forall i in iota(2).f(i)==7 ensures tabulate([2],f)[2]==7 do \
     end";
    "fun partial(f:fn(Nat)->Nat)requires exists i in iota(2).f(i)==7 ensures tabulate([2],f)[1]==7 do \
     end";
    "fun main()do let f=fun(i:Nat)=>if i==1 then 1/0 else 7 end have tabulate([2],f)[0]==7 by \
     arithmetic end";
    "fun main()do let f=fun(i:Nat)=>(9223372036854775807+1)-1 have \
     tabulate([2],f)[0]==9223372036854775807 by arithmetic end";
    "fun zero(f:fn(())->Nat)ensures tabulate([],f)[()]==7 do end";
    "fun main()do let f=fun(i:Nat)=>take(if i==1 then 1 else 2 end,iota(2)) have \
     size(tabulate([2],f)[1])==2 by arithmetic end";
    "fun main() => (r:Array[Nat,2])ensures r==[7,8]do var f:fn(Nat)->Nat=fun(i:Nat)=>i+7 have \
     tabulate([2],f)==[7,8]by arithmetic f:=fun(i:Nat)=>i+11 return tabulate([2],f)end";
    "fun order(f:fn((Nat,Nat))->Nat,a:Nat,b:Nat)requires f((a,b))==7 ensures f((b,a))==7 do end";
    "total fun unknown(f:fn(Nat)->Nat) => (r:Array[Nat,2])requires forall i in iota(2).f(i)==7 ensures \
     r==[7,7]do return tabulate([2],f)end";
  ]

let models () =
  let admitted =
    successful
      (checked
         "fun rows[m:Nat,n:Nat](shape:Array[Nat,m,n]) => (r:Array[Nat,m,n])ensures forall i in iota(m). \
          forall j in iota(n).r[i,j]==i*17+j*3+7 do let offset:Nat=7 let \
          f=fun(p:(Nat,Nat))=>p.0*17+p.1*3+offset return tabulate([m,n],f)end")
  in
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
  for rows = 0 to 5 do
    for columns = 0 to 4 do
      let expected = ref [] in
      for row = 0 to rows - 1 do
        for column = 0 to columns - 1 do
          expected := nat ((row * 17) + (column * 3) + 7) :: !expected
        done
      done;
      ensure
        (Interpret.run admitted ~entry:"rows"
           [ Interpret.Matrix ([ rows; columns ], Array.make (rows * columns) (nat 0)) ]
        = Ok (Interpret.Matrix ([ rows; columns ], Array.of_list (List.rev !expected))))
        "stored callback tabulation differs from independent rectangular model"
    done
  done

let proof_models () =
  let template =
    Syntax.parse ~file:"callback-grid-model.l"
      "fun model[m:Nat,n:Nat](shape:Array[Nat,m,n],f:fn((Nat,Nat))->Integer)requires m==rowCount requires \
       n==columnCount requires forall i in iota(m).forall j in iota(n). \
       f((i,j))==toInteger(i)*3+toInteger(j)*7+5 ensures forall i in iota(m). forall j in \
       iota(n).tabulate([m,n],f)[i,j]==toInteger(i)*3+toInteger(j)*7+claimOffset do end"
  in
  for rows = 0 to 2 do
    for columns = 0 to 2 do
      List.iter
        (fun delta ->
          let rec expression (source : Syntax.expr) =
            let node =
              match source.node with
              | Syntax.Name "rowCount" -> Syntax.Number (Z.of_int rows)
              | Syntax.Name "columnCount" -> Syntax.Number (Z.of_int columns)
              | Syntax.Name "claimOffset" -> Syntax.Number (Z.of_int (5 + delta))
              | Syntax.Quantify (q, binder, domain, body) ->
                  Syntax.Quantify (q, binder, domain, expression body)
              | Syntax.Binary (op, a, b) -> Syntax.Binary (op, expression a, expression b)
              | node -> node
            in
            { source with node }
          in
          let functions =
            List.map
              (fun (f : Syntax.function_decl) ->
                {
                  f with
                  requires = List.map expression f.requires;
                  ensures = List.map expression f.ensures;
                })
              template.functions
          in
          let report = Prove.run (Elaborate.check { template with functions }) in
          ensure
            (Prove.success report = (rows = 0 || columns = 0 || delta = 0))
            "quantified callback grid differs from independent empty/affine model")
        [ -1; 0; 1 ]
    done
  done

let () =
  List.iter (fun source -> ignore (successful (checked source))) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  models ();
  proof_models ();
  let program =
    L_language.Modules.load ~file:"../examples/callback_tabulation.l" |> Elaborate.check
  in
  let admitted = successful program in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "callback tabulation replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-55" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old callback tabulation replayed";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "main" && List.mem "contract:CallbackGrids::direct" goal.dependencies)
       report.goals)
    "callback grid imported dependencies";
  native admitted (Ok "reshape([2,3],[3,4,5,13,14,15])");
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      ensure
        (match (Interpret.run admitted ~entry:"main" [], expected) with
        | Ok value, Ok expected -> Interpret.display value = expected
        | Error error, Error prefix -> String.starts_with ~prefix error.message
        | _ -> false)
        "callback tabulation execution boundary";
      native admitted expected)
    [
      ( "fun collect(f:fn(Nat)->I64) => (r:Array[I64,3])do return tabulate([3],f)end fun \
         main() => (r:Array[I64,3])do let offset:I64=7 return collect(fun(i:Nat)=>offset)end",
        Ok "[7,7,7]" );
      ( "fun collect(f:fn(Nat)->I64) => (r:Array[I64,2])do return tabulate([2],f)end fun \
         main() => (r:Array[I64,2])do return collect(fun(i:Nat)=>if i==1 then 1/0 else 7 end)end",
        Error "DivisionByZero" );
      ( "fun collect(f:fn(Nat)->I64) => (r:Array[I64,0])do return tabulate([0],f)end fun \
         main() => (r:Array[I64,0])ensures r==[]do return collect(fun(i:Nat)=>1/0)end",
        Ok "[]" );
      ( "fun collect(f:fn(())->I64) => (r:Array[I64])do return tabulate([],f)end fun \
         main() => (r:Array[I64])do return collect(fun(i:())=>1/0)end",
        Error "DivisionByZero" );
      ( "fun collect(f:fn((Nat,Nat))->Nat) => (r:Array[Nat,2,3])do return tabulate([2,3],f)end fun \
         main() => (r:Array[Nat,2,3])do return collect(fun(p:(Nat,Nat))=>p.0*7+p.1)end",
        Ok "reshape([2,3],[0,1,2,7,8,9])" );
      ( "fun collect(f:fn(Nat)->Bytes) => (r:Array[Array[Nat,2],2])do return tabulate([2],f)end fun \
         main() => (r:Array[Array[Nat,2],2])do return collect(fun(i:Nat)=>take(if i==1 then 1 else 2 \
         end,iota(2)))end",
        Error "ShapeMismatch" );
      ( "record Cell do index:Nat,data:Array[Nat,2]end fun collect(f:fn(Nat)->Cell) => (r:Array[Cell,2])do \
         return tabulate([2],f)end fun main() => (r:Array[Cell,2])do return \
         collect(fun(i:Nat)=>Cell{index=i,data=[i,i+7]})end",
        Ok "[Cell{index=0,data=[0,7]},Cell{index=1,data=[1,8]}]" );
      ( "fun collect(f:fn(Nat)->I64) => (r:Array[I64,2])do return tabulate([2],f)end fun \
         main() => (r:Array[I64,2])do return collect(fun(i:Nat)=>(9223372036854775807+1)-1)end",
        Error "Overflow" );
    ];
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) "bad tabulation contract proved";
      ensure
        (try
           ignore (Prove.admit program);
           false
         with Diagnostic.Error _ -> true)
        "bad tabulation contract admitted";
      with_file ".l" (fun path ->
          let channel = open_out_bin path in
          Fun.protect
            ~finally:(fun () -> close_out channel)
            (fun () -> output_string channel source);
          with_file "" (fun output ->
              List.iter
                (fun arguments ->
                  let status, _, errors = execute "../bin/main.exe" arguments in
                  ensure (status = Unix.WEXITED 1 && errors <> "") "bad tabulation admitted by CLI")
                [
                  [ "check"; path ];
                  [ "run"; path ];
                  [ "build"; path; "-o"; output ];
                  [ "build"; path; "--development"; "-o"; output ];
                ])))
    [
      "fun use(f:fn(Nat)->I64)requires tabulate([2],f)==[7,7]do end fun main()do use(fun(i:Nat)=>if i==1 \
       then 1/0 else 7 end)end";
      "fun use(f:fn(Nat)->I64)requires tabulate([2],f)==[9223372036854775807,9223372036854775807]do end \
       fun main()do use(fun(i:Nat)=>(9223372036854775807+1)-1)end";
      "fun use(f:fn(Nat)->Nat)requires tabulate([2],f)==[7,8]do end fun main()do use(fun(i:Nat)=>i+8)end";
    ];
  Printf.printf "%d callback tabulation, coordinate, domain, replay, and native checks passed\n"
    !checks
