open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"callback-rank.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let successful program =
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (goal : Prove.evidence) ->
        if not (Prove.proved goal) then
          Printf.eprintf "%s: %s: %s\n%!" goal.subject goal.goal
            (Yojson.Basic.to_string (Prove.expression_json goal.proposition)))
      report.goals;
  ensure (Prove.success report) "callback rank proof";
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-callback-rank-" suffix in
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
        ("callback rank native: " ^ errors))

let good =
  [
    "fn saved[n:Nat](xs:Nat[n],f:Nat->Nat)returns(r:Nat[n])requires forall i in iota(n). \
     f(xs[i])==xs[i]+7 ensures forall i in iota(n).r[i]==xs[i]+7 do let lifted=rank(f,0)return \
     lifted(xs)end";
    "fn saved[n:Nat](xs:Nat[n],f:Ranked[Nat->Nat,0])returns(r:Nat[n])requires forall i in \
     iota(n).f(xs[i])==xs[i]+7 ensures forall i in iota(n).r[i]==xs[i]+7 do return f(xs)end";
    "fn apply[n:Nat](xs:Nat[n],f:Nat->Nat)returns(r:Nat[n])requires forall i in iota(n). \
     f(xs[i])==xs[i]+7 ensures forall i in iota(n).r[i]==xs[i]+7 do return rank(f,0)(xs)end";
    "fn rows[m:Nat,n:Nat](xs:Nat[m,n],f:Nat[n]->Nat)returns(r:Nat[m])requires forall i in \
     iota(m).f(tabulate([n],fn(j:Nat)=>xs[i,j]))==n ensures forall i in iota(m).r[i]==n do return \
     rank(f,1)(xs)end";
    "fn whole[n:Nat](xs:Nat[n],f:Nat[n]->Nat)requires f(xs)==7 ensures rank(f,1)(xs)==7 do end";
    "fn scalar(f:Nat->Nat,x:Nat)requires f(x)==7 ensures rank(f,0)(x)==7 do end";
    "fn zero(f:Nat->Nat,xs:Nat[])requires f(xs[()])==7 ensures rank(f,0)(xs)==7 do end";
    "fn empty(f:Nat->Nat,xs:Nat[0])ensures size(rank(f,0)(xs))==0 do end";
    "fn empty(f:Nat[0]->Nat,xs:Nat[0,0])ensures size(rank(f,1)(xs))==0 do end";
    "fn emptyCells(f:Nat[0]->Nat,xs:Nat[2,0])requires f(take(0,iota(0)))==7 ensures \
     rank(f,1)(xs)==[7,7]do end";
    "fn shape[m:Nat,n:Nat](xs:Nat[m,n],f:Nat[2]->Nat)requires n==2 requires forall i in \
     iota(m).f(tabulate([n],fn(j:Nat)=>xs[i,j]))==7 ensures forall i in iota(m). \
     rank(f,1)(xs)[i]==7 do end";
    "fn emptyResult(f:Nat->Nat[0],xs:Nat[2])requires forall i in iota(2).f(xs[i])==iota(0) ensures \
     size(rank(f,0)(xs))==0 do end";
    "record Pair do first:Nat,second:Nat end fn replicate[n:Nat](xs:Nat[n],p:Pair, \
     f:(Nat,Pair)->Nat)requires forall i in iota(n).f(xs[i],p)==xs[i]+p.second ensures forall i in \
     iota(n).rank(f,(0,0))(xs,p)[i]==xs[i]+p.second do end";
    "fn triple[n:Nat](xs:Nat[n],ys:Nat[n],offset:Nat,f:(Nat,Nat,Nat)->Nat)requires forall i in \
     iota(n).f(xs[i],ys[i],offset)==xs[i]*3+ys[i]+offset ensures forall i in iota(n). \
     rank(f,(0,0,0))(xs,ys,offset)[i]==xs[i]*3+ys[i]+offset do end";
    "fn paired[n:Nat](xs:Nat[n],ys:Nat[n],f:(Nat,Nat)->Nat)requires forall i in iota(n). \
     f(xs[i],ys[i])==xs[i]*3+ys[i]ensures forall i in iota(n). \
     rank(f,(0,0))(xs,ys)[i]==xs[i]*3+ys[i]do end";
    "fn replicate[n:Nat](xs:Nat[n],offset:Nat,f:(Nat,Nat)->Nat)requires forall i in iota(n). \
     f(xs[i],offset)==xs[i]+offset ensures forall i in iota(n). \
     rank(f,(0,0))(xs,offset)[i]==xs[i]+offset do end";
    "fn cells(f:Nat->Nat[2],xs:Nat[3])requires forall i in iota(3).f(xs[i])==[xs[i],xs[i]+7] \
     ensures forall i in iota(3).rank(f,0)(xs)[i,0]==xs[i] ensures forall i in iota(3). \
     rank(f,0)(xs)[i,1]==xs[i]+7 do end";
    "record Pair do first:Nat,second:Nat end fn pairs[n:Nat](xs:Nat[n],f:Nat->Pair)requires forall \
     i in iota(n). f(xs[i])==Pair{first=xs[i],second=xs[i]+7}ensures forall i in iota(n). \
     rank(f,0)(xs)[i].first==xs[i]and rank(f,0)(xs)[i].second==xs[i]+7 do end";
    "fn main()returns(r:Nat[3])ensures r==iota(3)+7 do let f=fn(x:Nat)=>x+7 have \
     rank(f,0)(iota(3))==iota(3)+7 by arithmetic return rank(f,0)(iota(3))end";
    "fn main()returns(r:Nat[3])ensures r==iota(3)+7 do let fs=[fn(x:Nat)=>x+7] have \
     rank(fs[0],0)(iota(3))==iota(3)+7 by arithmetic return rank(fs[0],0)(iota(3))end";
    "fn main()returns(r:Nat[3])ensures r==iota(3)+7 do let make=fn()=>fn(x:Nat)=>x+7 have \
     rank(make(),0)(iota(3))==iota(3)+7 by arithmetic return rank(make(),0)(iota(3))end";
    "fn main()returns(r:Nat[3])ensures r==iota(3)+11 do var f:Nat->Nat=fn(x:Nat)=>x+7 have \
     rank(f,0)(iota(3))==iota(3)+7 by arithmetic f:=fn(x:Nat)=>x+11 return rank(f,0)(iota(3))end";
  ]

let bad =
  [
    "fn diagonal[n:Nat](xs:Nat[n,n],f:Nat[n]->Nat)requires forall i in iota(n). \
     f(tabulate([n],fn(j:Nat)=>xs[i,j]))==7 ensures f(tabulate([n],fn(j:Nat)=>xs[j,j]))==7 do end";
    "fn missing(f:Nat->Nat,xs:Nat[2])ensures rank(f,0)(xs)==xs do end";
    "fn later(f:Nat->Nat)requires f(0)==7 ensures rank(f,0)(iota(2))[0]==7 do end";
    "fn wrong(f:Nat->Nat,xs:Nat[2])requires forall i in iota(2).f(xs[i])==xs[i]+7 ensures \
     rank(f,0)(xs)==xs+8 do end";
    "fn different(f:Nat->Nat,g:Nat->Nat,xs:Nat[2])requires forall i in iota(2).f(xs[i])==7 ensures \
     rank(g,0)(xs)==[7,7]do end";
    "fn order(f:(Nat,Nat)->Nat,x:Nat,y:Nat)requires f(x,y)==7 ensures rank(f,(0,0))(y,x)==7 do end";
    "fn shape[m:Nat,n:Nat](xs:Nat[m,n],f:Nat[2]->Nat)requires forall i in iota(m). \
     f(tabulate([n],fn(j:Nat)=>xs[i,j]))==7 ensures size(rank(f,1)(xs))==m do end";
    "fn emptyShape[n:Nat](xs:Nat[0,n],f:Nat[2]->Nat)ensures size(rank(f,1)(xs))==0 do end";
    "fn frames[n:Nat,m:Nat](xs:Nat[n],ys:Nat[m],f:(Nat,Nat)->Nat)ensures \
     size(rank(f,(0,0))(xs,ys))==n do end";
    "fn nested(xs:Array[Bytes,2],f:Nat[2]->Nat)requires forall i in iota(2).f(xs[i])==7 ensures \
     rank(f,0)(xs)==[7,7]do end";
    "fn main()do let f=fn(x:I64)=>(x+1)-1 have \
     rank(f,0)([9223372036854775807])==[9223372036854775807]by arithmetic end";
    "fn main()do let f=fn(x:Nat)=>if x==1 then 1/0 else 7 end have rank(f,0)(iota(2))[0]==7 by \
     arithmetic end";
    "fn main()returns(r:Nat[3])ensures r==iota(3)+7 do var f:Nat->Nat=fn(x:Nat)=>x+7 have \
     rank(f,0)(iota(3))==iota(3)+7 by arithmetic f:=fn(x:Nat)=>x+11 return rank(f,0)(iota(3))end";
    "total fn unknown(f:Nat->Nat)returns(r:Nat[2])requires forall i in iota(2).f(i)==7 ensures \
     r==[7,7]do return rank(f,0)(iota(2))end";
    "fn main()do let fs=[fn(x:Nat)=>7]have size(rank(fs[1],0)(iota(0)))==0 by arithmetic end";
    "fn main()do let f:Nat->Nat[0]=fn(x:Nat)=>take(0,iota(1)/0) have size(rank(f,0)(iota(2)))==0 \
     by arithmetic end";
    "fn rows[m:Nat,n:Nat](xs:Nat[m,n],f:Nat[n]->Nat)requires forall i in iota(m). \
     f(tabulate([n],fn(j:Nat)=>xs[i,n-1-j]))==7 ensures forall i in iota(m). rank(f,1)(xs)[i]==7 \
     do end";
    "fn rows[m:Nat,n:Nat](xs:Nat[m,n],ys:Nat[m,n],f:Nat[n]->Nat)requires forall i in iota(m). \
     f(tabulate([n],fn(j:Nat)=>xs[i,j]))==7 ensures forall i in iota(m).rank(f,1)(ys)[i]==7 do end";
  ]

let models () =
  let admitted =
    successful
      (checked
         "fn widths[m:Nat,n:Nat](xs:Nat[m,n],offset:Nat)returns(r:Nat[m])ensures forall i in \
          iota(m).r[i]==n+offset do let f=fn(cell:Nat[n])=>size(cell)+offset return \
          rank(f,1)(xs)end fn \
          paired[m:Nat,n:Nat](xs:Integer[m,n],ys:Integer[m,n])returns(r:Integer[m,n])ensures \
          r==xs*3+ys do let f=fn(x:Integer,y:Integer)=>x*3+y return rank(f,(0,0))(xs,ys)end")
  in
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n)
  and integer n = Interpret.Num (Syntax.Integer, Z.of_int n) in
  for rows = 0 to 4 do
    for width = 0 to 4 do
      let input =
        Interpret.Matrix ([ rows; width ], Array.init (rows * width) (fun i -> nat ((i * 3) + 7)))
      in
      ensure
        (Interpret.run admitted ~entry:"widths" [ input; nat 7 ]
        = Ok (Interpret.Vector (Array.make rows (nat (width + 7)))))
        "callback rank differs from independent cell-width model";
      let left = Array.init (rows * width) (fun i -> integer ((i * 7) - 19))
      and right = Array.init (rows * width) (fun i -> integer (11 - (i * 3))) in
      let expected =
        Array.init (rows * width) (fun i -> integer ((((i * 7) - 19) * 3) + 11 - (i * 3)))
      in
      ensure
        (Interpret.run admitted ~entry:"paired"
           [ Interpret.Matrix ([ rows; width ], left); Interpret.Matrix ([ rows; width ], right) ]
        = Ok (Interpret.Matrix ([ rows; width ], expected)))
        "callback rank differs from independent asymmetric coordinate model"
    done
  done

let proof_models () =
  let template =
    Syntax.parse ~file:"callback-rank-model.l"
      "fn rows[m:Nat,n:Nat](xs:Nat[m,n],f:Nat[n]->Nat)requires m==rowCount requires n==width \
       requires forall i in iota(m).f(tabulate([n],fn(j:Nat)=>xs[i,j]))==n+7 ensures forall i in \
       iota(m).rank(f,1)(xs)[i]==n+claim do end"
  in
  for rows = 0 to 2 do
    for width = 0 to 2 do
      List.iter
        (fun delta ->
          let rec expression (source : Syntax.expr) =
            let node =
              match source.node with
              | Syntax.Name "rowCount" -> Syntax.Number (Z.of_int rows)
              | Syntax.Name "width" -> Syntax.Number (Z.of_int width)
              | Syntax.Name "claim" -> Syntax.Number (Z.of_int (7 + delta))
              | Syntax.Binary (op, a, b) -> Syntax.Binary (op, expression a, expression b)
              | Syntax.Quantify (q, b, d, p) -> Syntax.Quantify (q, b, d, expression p)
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
          ensure
            (Prove.success (Prove.run (Elaborate.check { template with functions }))
            = (rows = 0 || delta = 0))
            "callback rank proof differs from independent frame-count model")
        [ -1; 0; 1 ]
    done
  done

let () =
  List.iter (fun source -> ignore (successful (checked source))) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  models ();
  proof_models ();
  let program = L_language.Modules.load ~file:"../examples/callback_rank.l" |> Elaborate.check in
  let admitted = successful program in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "callback rank replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-56" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old callback rank replayed";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "main" && List.mem "contract:CallbackRank::cells" goal.dependencies)
       report.goals)
    "callback rank imported dependencies";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         List.mem "trusted rank cell rules" goal.dependencies
         && List.mem "trusted pure callback rules" goal.dependencies)
       report.goals)
    "callback rank trusted dependencies";
  native admitted (Ok "([10,10],[7,11,15])");
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      ensure
        (match (Interpret.run admitted ~entry:"main" [], expected) with
        | Ok value, Ok expected -> Interpret.display value = expected
        | Error error, Error prefix -> String.starts_with ~prefix error.message
        | _ -> false)
        "callback rank execution boundary";
      native admitted expected)
    [
      ( "fn use(f:Nat->Nat)returns(r:Nat[3])do let lifted=rank(f,0)return lifted(iota(3))end fn \
         main()returns(r:Nat[3])do let offset:Nat=7 return use(fn(x:Nat)=>x+offset)end",
        Ok "[7,8,9]" );
      ( "fn use(f:Ranked[Nat->Nat,0])returns(r:Nat[3])do return f(iota(3))end fn \
         main()returns(r:Nat[3])do return use(rank(fn(x:Nat)=>x+7,0))end",
        Ok "[7,8,9]" );
      ( "fn use(f:Nat->Nat)returns(r:Nat[2])do return rank(f,0)(iota(2))end fn \
         main()returns(r:Nat[2])do return use(fn(x:Nat)=>if x==1 then 1/0 else 7 end)end",
        Error "DivisionByZero" );
      ( "fn use(f:I64->I64)returns(r:I64[1])do return rank(f,0)([9223372036854775807])end fn \
         main()returns(r:I64[1])do return use(fn(x:I64)=>(x+1)-1)end",
        Error "Overflow" );
      ( "fn use(f:Nat[0]->Nat)returns(r:Nat[2])do return rank(f,1)(reshape([2,0],iota(0)))end fn \
         main()returns(r:Nat[2])do return use(fn(x:Nat[0])=>7)end",
        Ok "[7,7]" );
      ( "fn use(f:Nat[0]->Nat)returns(r:Nat[0])do return rank(f,1)(reshape([0,0],iota(0)))end fn \
         main()returns(r:Nat[0])do return use(fn(x:Nat[0])=>1/0)end",
        Ok "[]" );
      ( "fn use(f:Nat->Nat)returns(r:Nat)do return rank(f,0)(reshape([],iota(1)))end fn \
         main()returns(r:Nat)do return use(fn(x:Nat)=>1/0)end",
        Error "DivisionByZero" );
      ( "fn use(f:Nat->Nat[2])returns(r:Nat[3,2])do return rank(f,0)(iota(3))end fn \
         main()returns(r:Nat[3,2])do return use(fn(x:Nat)=>[x,x+7])end",
        Ok "reshape([3,2],[0,7,1,8,2,9])" );
      ( "record Pair do left:Nat,right:Nat end fn use(f:Nat->Pair)returns(r:Array[Pair,2])do \
         return rank(f,0)(iota(2))end fn main()returns(r:Array[Pair,2])do return \
         use(fn(x:Nat)=>Pair{left=x,right=x+7})end",
        Ok "[Pair{left=0,right=7},Pair{left=1,right=8}]" );
      ( "fn use[n:Nat,m:Nat](xs:Nat[n],ys:Nat[m],f:(Nat,Nat)->Nat)returns(r:Nat[n])do return \
         rank(f,(0,0))(xs,ys)end fn main()returns(r:Nat[2])do return \
         use(iota(2),iota(3),fn(x:Nat,y:Nat)=>x+y)end",
        Error "ShapeMismatch" );
      ( "fn use[n:Nat](xs:Nat[0,n],f:Nat[2]->Nat)returns(r:Nat[0])do return rank(f,1)(xs)end fn \
         main()returns(r:Nat[0])do return use(reshape([0,3],iota(0)),fn(x:Nat[2])=>7)end",
        Error "ShapeMismatch" );
    ];
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) "bad rank precondition proved";
      ensure
        (try
           ignore (Prove.admit program);
           false
         with Diagnostic.Error _ -> true)
        "bad rank precondition admitted";
      with_file ".l" (fun path ->
          let channel = open_out_bin path in
          Fun.protect
            ~finally:(fun () -> close_out channel)
            (fun () -> output_string channel source);
          with_file "" (fun output ->
              List.iter
                (fun arguments ->
                  let status, _, errors = execute "../bin/main.exe" arguments in
                  ensure
                    (status = Unix.WEXITED 1 && errors <> "")
                    "bad callback rank admitted by CLI")
                [
                  [ "check"; path ];
                  [ "run"; path ];
                  [ "build"; path; "-o"; output ];
                  [ "build"; path; "--development"; "-o"; output ];
                ])))
    [
      "fn use(f:Nat->Nat)requires rank(f,0)(iota(2))==[7,7]do end fn main()do use(fn(x:Nat)=>if \
       x==1 then 1/0 else 7 end)end";
      "fn use(f:I64->I64)requires rank(f,0)([9223372036854775807])==[9223372036854775807]do end fn \
       main()do use(fn(x:I64)=>(x+1)-1)end";
      "fn use(f:Nat->Nat[2])requires rank(f,0)(iota(2))==reshape([2,2],[0,1,1,2])do end fn \
       main()do use(fn(x:Nat)=>take(if x==1 then 1 else 2 end,[x,x+1]))end";
    ];
  Printf.printf "%d callback rank, frame, domain, model, replay, and native checks passed\n" !checks
