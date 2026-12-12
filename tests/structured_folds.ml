open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"structured-folds.l" source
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
  ensure (Prove.success report) "structured fold proof";
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-structured-folds-" suffix in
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
        ("structured fold native: " ^ errors))

let good =
  [
    "fn left[n:Nat](xs:Array[Bytes,n])requires forall x in xs.size(x)==2 ensures \
     size(scanl(fn(a:Nat[2],x:Nat[2])=>x,iota(2),xs))==n+1 do end";
    "fn left(seed:Bytes,xs:Nat[2])requires size(seed)==2 ensures \
     size(scanl(fn(a:Nat[2],x:Nat)=>a,seed,xs))==3 do end";
    "fn right(seed:Bytes,xs:Nat[2])requires size(seed)==2 ensures \
     size(foldr(fn(x:Nat,a:Nat[2])=>a,seed,xs))==2 do end";
    "fn result[n:Nat](xs:Nat[n],value:Bytes)requires size(value)==2 ensures \
     size(scanl(fn(a:Nat[2],x:Nat)=>value,iota(2),xs))==n+1 do end";
    "fn empty(seed:Bytes,xs:Nat[0])ensures scanl(fn(a:Nat[2],x:Nat)=>iota(3),seed,xs)==[seed]do end";
    "fn empty(xs:Nat[0])ensures \
     scanl(fn(a:Nat[2],x:Nat)=>take(2,iota(1))/0,iota(2),xs)==[iota(2)]do end";
    "fn product[n:Nat](xs:Array[(Bytes,Nat),n])requires forall x in xs.size(x.0)==2 ensures \
     size(scanl(fn(a:Nat,x:(Nat[2],Nat))=>a+x.1,size(iota(0)),xs))==n+1 do end";
    "record Row do values:Bytes end fn rows[n:Nat](xs:Array[Row,n])requires forall x in \
     xs.size(x.values)==2 ensures \
     size(scanl(fn(a:Nat,x:Row)=>a+size(x.values),size(iota(0)),xs))==n+1 do end";
    "fn tuple[n:Nat](xs:Integer[n])ensures \
     scanl(fn(a:(Integer,Nat),x:Integer)=>(a.0+x,a.1+1),(toInteger(0),size(iota(0))),xs)[0] \
     ==(toInteger(0),size(iota(0)))do end";
    "fn short()ensures foldl(fn(a:Nat[2],x:Nat)=>take(2,iota(3)),iota(2),[0])==iota(2)do end";
    "fn right()ensures foldr(fn(x:Nat,a:Nat[2])=>take(2,iota(3)),iota(2),[0])==iota(2)do end";
    "type Entry=Value(Nat[2])fn active(seed:Entry)ensures match \
     foldl(fn(a:Entry,x:I64)=>Value(take(2,iota(3))), seed,[0])with Value(v)=>size(v)==2 end do \
     end";
    "record Row[n:Nat]do values:Nat[n]end fn \
     rows[n:Nat,k:Nat](xs:Array[Row[k],n],shapeData:Nat[k])requires k==2 ensures \
     size(scanl(fn(a:Nat,x:Row[2])=>a+size(x.values),size(iota(0)),xs))==n+1 do end";
    "fn nested[n:Nat](xs:Array[Array[Bytes,1],n])requires forall x in xs.forall y in x.size(y)==2 \
     ensures size(scanl(fn(a:Nat,x:Array[Nat[2],1])=>a+size(x[0]),size(iota(0)),xs))==n+1 do end";
  ]

let bad =
  [
    "fn unknown[n:Nat](xs:Array[Bytes,n])ensures \
     size(scanl(fn(a:Nat[2],x:Nat[2])=>x,iota(2),xs))==n+1 do end";
    "fn narrow(seed:Bytes,xs:Nat[1])ensures size(scanl(fn(a:Nat[2],x:Nat)=>a,seed,xs))==2 do end";
    "fn seed(xs:Nat[1])ensures size(scanl(fn(a:Nat[2],x:Nat)=>a,take(3,iota(3)),xs))==2 do end";
    "fn result(xs:Nat[1],value:Bytes)ensures size(scanl(fn(a:Nat[2],x:Nat)=>value,iota(2),xs))==2 \
     do end";
    "fn later()ensures size(scanl(fn(a:Nat[2],x:Nat)=> take(if x==1 then 1 else 2 \
     end,iota(2)),iota(2),[0,1]))==3 do end";
    "fn eager()ensures size(scanl(fn(a:Nat[0],x:Nat)=>take(0,iota(1)/0),iota(0),[0]))==2 do end";
    "fn overflow()ensures scanl(fn(a:(I64,Nat),x:I64)=>((a.0+x)-x,a.1+1), \
     (9223372036854775807,size(iota(0))),[1])[0].1==0 do end";
    "fn later()ensures scanl(fn(a:(I64,Nat),x:I64)=>(if x==7 then 1/0 else a.0 end,a.1+1), \
     (3,size(iota(0))),[3,7])[0].0==3 do end";
    "fn current(seed:Bytes,xs:Nat[1])requires size(seed)==3 ensures \
     size(foldl(fn(a:Nat[2],x:Nat)=>a,seed,xs))==3 do end";
    "fn domain()ensures scanl(fn(a:Nat[2],x:Nat)=>iota(2),iota(2)/0,[])[0]==iota(2)do end";
    "type Entry=Value(Nat[2])fn payload(seed:Entry)ensures match \
     foldl(fn(a:Entry,x:I64)=>Value(take(1,iota(2))), seed,[0])with Value(v)=>size(v)==2 end do \
     end";
    "fn narrowEmpty[n:Nat](seed:(Bytes,Nat),xs:Nat[n])requires n==0 requires size(seed.0)==3 \
     ensures size(foldl(fn(a:(Nat[2],Nat),x:Nat)=>a,seed,xs).0)==2 do end";
    "record Row[n:Nat]do values:Nat[n]end fn \
     rows[n:Nat,k:Nat](xs:Array[Row[k],n],shapeData:Nat[k])requires k==3 ensures \
     size(scanl(fn(a:Nat,x:Row[2])=>a+size(x.values),size(iota(0)),xs))==n+1 do end";
    "fn nested[n:Nat](xs:Array[Array[Bytes,1],n])requires forall x in xs.forall y in x.size(y)==3 \
     ensures size(scanl(fn(a:Nat,x:Array[Nat[2],1])=>a+size(x[0]),size(iota(0)),xs))==n+1 do end";
  ]

let shape_models () =
  let template =
    Syntax.parse ~file:"structured-fold-shapes.l"
      "fn model(xs:Array[Bytes,3])requires forall i in iota(3).size(xs[i])== (if i==0 then length0 \
       else if i==1 then length1 else length2 end end) ensures \
       size(scanl(fn(a:Nat[2],x:Nat[2])=>x,iota(2),xs))==4 do end"
  in
  for first = 0 to 3 do
    for second = 0 to 3 do
      for third = 0 to 3 do
        let rec expression (source : Syntax.expr) =
          let node =
            match source.node with
            | Syntax.Name "length0" -> Syntax.Number (Z.of_int first)
            | Syntax.Name "length1" -> Syntax.Number (Z.of_int second)
            | Syntax.Name "length2" -> Syntax.Number (Z.of_int third)
            | Syntax.Binary (op, a, b) -> Syntax.Binary (op, expression a, expression b)
            | Syntax.If (condition, yes, no) ->
                Syntax.If (expression condition, expression yes, expression no)
            | Syntax.Quantify (quantifier, binder, domain, body) ->
                Syntax.Quantify (quantifier, binder, domain, expression body)
            | node -> node
          in
          { source with node }
        in
        let functions =
          List.map
            (fun (f : Syntax.function_decl) -> { f with requires = List.map expression f.requires })
            template.functions
        in
        let program = Elaborate.check { template with functions } in
        ensure
          (Prove.success (Prove.run program) = (first = 2 && second = 2 && third = 2))
          (Printf.sprintf
             "shape admission differs from independent per-element length model: %d,%d,%d" first
             second third)
      done
    done
  done

let execution_models () =
  let admitted =
    checked
      "fn left[n:Nat](xs:Array[Bytes,n])returns(r:Nat[2])do return \
       foldl(fn(a:Nat[2],x:Nat[2])=>x,iota(2),xs)end fn \
       right[n:Nat](xs:Array[Bytes,n])returns(r:Nat[2])do return \
       foldr(fn(x:Nat[2],a:Nat[2])=>x,iota(2),xs)end fn scan[n:Nat](xs:Array[Bytes,n])returns \
       exists k:Nat.(r:Array[Nat[2],k])do return scanl(fn(a:Nat[2],x:Nat[2])=>x,iota(2),xs)end"
    |> Prove.admit
  in
  let vector length =
    Interpret.Vector (Array.init length (fun i -> Interpret.Num (Syntax.Nat, Z.of_int i)))
  in
  let rec sequences length =
    if length = 0 then [ [] ]
    else
      List.concat_map (fun tail -> List.init 4 (fun head -> head :: tail)) (sequences (length - 1))
  in
  for length = 0 to 3 do
    List.iter
      (fun widths ->
        let values =
          List.mapi
            (fun position width ->
              Interpret.Vector
                (Array.init width (fun index ->
                     Interpret.Num (Syntax.Nat, Z.of_int ((position * 7) + index + 3)))))
            widths
        in
        List.iter
          (fun entry ->
            let expected =
              if List.exists (fun width -> width <> 2) widths then Error "ShapeMismatch"
              else if entry = "scan" then Ok (Interpret.Vector (Array.of_list (vector 2 :: values)))
              else
                match values with
                | [] -> Ok (vector 2)
                | first :: _ when entry = "right" -> Ok first
                | _ -> Ok (List.hd (List.rev values))
            in
            ensure
              (match
                 ( Interpret.run admitted ~entry [ Interpret.Vector (Array.of_list values) ],
                   expected )
               with
              | Ok actual, Ok expected -> actual = expected
              | Error error, Error prefix -> String.starts_with ~prefix error.message
              | _ -> false)
              "structured fold differs from independent shape/order model")
          [ "left"; "right"; "scan" ])
      (sequences length)
  done

let () =
  List.iter (fun source -> ignore (successful (checked source))) good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source)
    bad;
  shape_models ();
  execution_models ();
  let program = L_language.Modules.load ~file:"../examples/structured_folds.l" |> Elaborate.check in
  let admitted = successful program in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "structured fold replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-53" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old fold shape report replayed";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "summary"
         && List.mem "theorem:StructuredFoldLaws::summarize" goal.dependencies
         && List.mem "trusted ordered fold and scan rules" goal.dependencies
         && List.mem "trusted vector induction" goal.dependencies)
       report.goals)
    "structured fold imported dependencies";
  native admitted (Ok "[[0,1],[0,1],[0,1]]");
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      ensure
        (match (Interpret.run admitted ~entry:"main" [], expected) with
        | Ok value, Ok expected -> Interpret.display value = expected
        | Error error, Error prefix -> String.starts_with ~prefix error.message
        | _ -> false)
        "structured fold interpreter boundary";
      native admitted expected)
    [
      ( "fn main()returns(r:Array[Nat[2],2])do return \
         scanl(fn(a:Nat[2],x:Nat)=>take(2,iota(3)),iota(2),[0])end",
        Ok "[[0,1],[0,1]]" );
      ( "fn build(value:Bytes)returns(r:Array[Nat[2],2])do return \
         scanl(fn(a:Nat[2],x:Nat)=>value,iota(2),[0])end fn main()returns(r:Array[Nat[2],2])do \
         return build(iota(3))end",
        Error "ShapeMismatch" );
      ( "fn build(value:Bytes)returns(r:Array[Nat[2],3])do return scanl(fn(a:Bytes,x:Nat)=>if x==0 \
         then value else iota(2)end,iota(2),[0,1])end fn main()returns(r:Array[Nat[2],3])do return \
         build(iota(3))end",
        Error "ShapeMismatch" );
      ( "fn build(value:Bytes)do scanl(fn(a:Bytes,x:Nat)=>if x==0 then value else iota(2)/0 \
         end,iota(2),[0,1])end fn main()do build(iota(3))end",
        Error "ShapeMismatch" );
      ( "fn build(value:Bytes)do scanl(fn(a:Bytes,x:Nat)=>value,iota(2),[0])end fn main()do \
         build(iota(3))end",
        Error "ShapeMismatch" );
      ( "fn build(value:Bytes)returns(r:Array[Nat[2],2])do let step=fn(a:Nat[2],x:Nat)=>value \
         return scanl(step,iota(2),[0])end fn main()returns(r:Array[Nat[2],2])do return \
         build(iota(1))end",
        Error "ShapeMismatch" );
      ( "fn build(value:Bytes)returns(r:Nat[2])do return \
         foldr(fn(x:Nat,a:Nat[2])=>value,iota(2),[0])end fn main()returns(r:Nat[2])do return \
         build(iota(3))end",
        Error "ShapeMismatch" );
      ( "fn main()returns(r:Array[Nat[2],1])do return \
         scanl(fn(a:Nat[2],x:Nat)=>take(2,iota(1))/0,iota(2),[])end",
        Ok "[[0,1]]" );
      ( "record Stats do count:Nat,amount:I64 end fn main()returns(r:Stats)do return \
         foldl(fn(a:Stats,x:I64)=>Stats{count=a.count+1,amount=a.amount+x}, \
         Stats{count=0,amount=7},[3,-11])end",
        Ok "Stats{count=2,amount=-1}" );
      ( "record Stats do count:Nat,amount:I64 end fn main()returns(r:Stats)do return \
         foldl(fn(a:Stats,x:I64)=>Stats{count=a.count+1,amount=(a.amount+x)-x}, \
         Stats{count=0,amount=9223372036854775807},[1])end",
        Error "Overflow" );
      ( "fn main()returns(r:Array[(I64,Nat),3])do return scanl(fn(a:(I64,Nat),x:I64)=>(if x==7 \
         then 1/0 else a.0 end,a.1+1), (3,size(iota(0))),[3,7])end",
        Error "DivisionByZero" );
    ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fn main()do have size(scanl(fn(a:Nat[2],x:Nat)=>take(1,iota(2)), iota(2),[0]))==2 by \
             arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "structured fold domain admitted by CLI")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d structured fold, shape, domain, replay, and native checks passed\n" !checks
