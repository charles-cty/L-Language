open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"callback-folds.l" source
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
  ensure (Prove.success report) "callback fold proof";
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-callback-folds-" suffix in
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
        ("callback fold native: " ^ errors))

let good =
  [
    "fun main() => (r:Nat)ensures r==2 do let row=(iota(2),size(iota(7))) let \
     f=fun(x:(Bytes,Nat))=>size(x.0) have f(row)==2 by arithmetic return f(row)end";
    "fun use(f:fn(Bytes,Nat)->Nat,x:Bytes)requires size(x)==2 requires f(x,7)==9 do end fun main()do \
     use(fun(x:Array[Nat,2],y:Nat)=>size(x)+y,iota(2))end";
    "fun main()do let rows=[iota(2),iota(2)]let f=fun(x:Array[Array[Nat,2],2])=>size(x[0]) have f(rows)==2 \
     by arithmetic end";
    "fun left(f:fn(Nat,Nat)->Nat)requires f(0,3)==7 requires f(7,11)==19 ensures \
     foldl(f,size(iota(0)),[3,11])==19 ensures scanl(f,size(iota(0)),[3,11])==[0,7,19]do end";
    "fun right(f:fn(Nat,Nat)->Nat)requires f(11,0)==7 requires f(3,7)==19 ensures \
     foldr(f,size(iota(0)),[3,11])==19 do end";
    "fun lower(f:fn(Nat,Nat)->Nat)requires f(0,3)>=7 requires forall a in iota(10).f(a,11)>=a+3 \
     requires f(0,3)<10 ensures foldl(f,size(iota(0)),[3,11])>=10 do end";
    "fun empty(f:fn(Nat,Nat)->Nat,xs:Array[Nat,0])ensures foldl(f,size(iota(7)),xs)==7 ensures \
     foldr(f,size(iota(7)),xs)==7 ensures scanl(f,size(iota(7)),xs)==[7]do end";
    "fun folded(f:fn(Nat,Nat)->Nat) => (r:Nat)requires foldl(f,size(iota(0)),[3,11])==19 ensures \
     r==19 do return foldl(f,0,[3,11])end fun main() => (r:Nat)ensures r==19 do return \
     folded(fun(a:Nat,x:Nat)=>if x==3 then 7 else a+12 end)end";
    "fun stored[n:Nat](xs:Array[Integer,n])ensures \
     foldl((fun(a:Integer,x:Integer)=>a-x),toInteger(7),xs)==foldl(sub,toInteger(7),xs)do end";
    "fun symbolic[n:Nat](xs:Array[Integer,n])do let f=fun(a:Integer,x:Integer)=>a-x have \
     foldl(f,toInteger(7),xs)==foldl(sub,toInteger(7),xs)by arithmetic have \
     scanl(f,toInteger(7),xs)[0]==7 by arithmetic end";
    "fun stored()ensures foldl((fun(a:I64,x:I64)=>a+x),7,[3,11])==21 do end";
    "fun main() => (r:Nat)ensures r==21 do let saved=(fun(a:Nat,x:Nat)=>a+x,7) have \
     foldl(saved.0,size(iota(7)),[3,11])==21 by arithmetic return foldl(saved.0,7,[3,11])end";
    "record Box do step:fn(Nat,Nat)->Nat end fun main() => (r:Array[Nat,3])ensures r==[7,10,21]do let \
     box=Box{step=fun(a:Nat,x:Nat)=>a+x} have scanl(box.step,size(iota(7)),[3,11])==[7,10,21] by \
     arithmetic return scanl(box.step,7,[3,11])end";
    "fun main() => (r:Nat)ensures r==21 do let saved=[fun(a:Nat,x:Nat)=>a+x] have \
     foldr(saved[0],size(iota(7)),[3,11])==21 by arithmetic return foldr(saved[0],7,[3,11])end";
    "fun main() => (r:Nat)ensures r==21 do let factory=fun()=>fun(a:Nat,x:Nat)=>a+x have \
     foldl(factory(),size(iota(7)),[3,11])==21 by arithmetic return foldl(factory(),7,[3,11])end";
    "fun shape(seed:Bytes)requires size(seed)==2 ensures \
     size(scanl((fun(a:Array[Nat,2],x:Nat)=>a),seed,[0]))==2 do end";
    "fun first(f:fn(Nat,Nat)->Nat)requires exists i in iota(2). f(0,i)==7 ensures \
     foldl(f,size(iota(0)),[0])==f(0,0)do end";
    "fun main() => (r:Nat)ensures r==11 do var f:fn(Nat,Nat)->Nat=fun(a:Nat,x:Nat)=>a+x have \
     foldl(f,size(iota(0)),[3])==3 by arithmetic f:=fun(a:Nat,x:Nat)=>a+x+8 return \
     foldl(f,0,[3])end";
  ]

let bad =
  [
    "total fun unknown(f:fn(Nat,Nat)->Nat) => (r:Nat)requires f(0,3)==7 requires f(7,11)==19 \
     ensures r==19 do return foldl(f,0,[3,11])end";
    "fun main()do let rows=[take(1,iota(2)),take(2,iota(2))] let f=fun(x:Array[Array[Nat,2],2])=>size(x) \
     have f(rows)==2 by arithmetic end";
    "fun missing(f:fn(Nat,Nat)->Nat)ensures foldl(f,size(iota(0)),[3,11])==19 do end";
    "fun later(f:fn(Nat,Nat)->Nat)requires f(0,3)==7 ensures scanl(f,size(iota(0)),[3,11])[0]==0 do \
     end";
    "fun wrong(f:fn(Nat,Nat)->Nat)requires f(0,3)==7 requires f(11,7)==19 ensures \
     foldl(f,size(iota(0)),[3,11])==19 do end";
    "fun different(f:fn(Nat,Nat)->Nat,g:fn(Nat,Nat)->Nat)requires f(0,3)==7 requires f(7,11)==19 \
     ensures foldl(g,size(iota(0)),[3,11])==19 do end";
    "fun stale() => (r:Nat)ensures r==3 do var f:fn(Nat,Nat)->Nat=fun(a:Nat,x:Nat)=>a+x have \
     foldl(f,size(iota(0)),[3])==3 by arithmetic f:=fun(a:Nat,x:Nat)=>a+x+8 return \
     foldl(f,0,[3])end";
    "fun later(f:fn(Nat,Nat)->Nat)requires exists i in iota(2). f(0,i)==7 ensures \
     foldl(f,size(iota(0)),[1])==f(0,1)do end";
    "fun main()do let f=fun(a:I64,x:I64)=>if x==11 then 1/0 else 7 end have scanl(f,0,[3,11])[0]==0 \
     by arithmetic end";
    "fun main()do let f=fun(a:I64,x:I64)=>(a+x)-x have \
     foldl(f,9223372036854775807,[1])==9223372036854775807 by arithmetic end";
    "fun main()do let values:Array[I64,2]=[3,7]let f=fun(a:I64,x:I64)=>a+values[2]-values[2] have \
     foldl(f,7,[3])==7 by arithmetic end";
    "fun main()do let f=fun(a:Array[Nat,2],x:Nat)=>a have size(scanl(f,take(3,iota(3)),[0]))==2 by \
     arithmetic end";
    "fun empty(f:fn(Nat,Nat)->Nat)ensures foldl(f,size(iota(0))/0,[])==0 do end";
  ]

let finite_models () =
  let template =
    Syntax.parse ~file:"finite-callback-fold-model.l"
      "fun model(f:fn(Integer,Integer)->Integer)requires f(firstLeft,firstRight)==middleValue \
       requires f(secondLeft,secondRight)==finalValue ensures \
       foldl(f,toInteger(seedValue),[item0,item1])==expectedValue do end"
  in
  let random = Random.State.make [| 0x434246; 0x464f4c44 |] in
  let number n = Z.of_int n in
  for sample = 0 to 35 do
    let seed = Random.State.int random 15 - 7
    and first = Random.State.int random 13 - 6
    and second = Random.State.int random 11 - 5 in
    List.iter
      (fun operation ->
        let left0, right0 = if operation = "foldr" then (second, seed) else (seed, first) in
        let middle = (3 * left0) - right0 + 2 in
        let left1, right1 = if operation = "foldr" then (first, middle) else (middle, second) in
        let final = (3 * left1) - right1 + 2 in
        List.iter
          (fun correct ->
            let bindings =
              [
                ("firstLeft", left0);
                ("firstRight", right0);
                ("middleValue", middle);
                ("secondLeft", left1);
                ("secondRight", right1);
                ("finalValue", final);
                ("seedValue", seed);
                ("item0", first);
                ("item1", second);
              ]
            in
            let rec expression (source : Syntax.expr) =
              let node =
                match source.node with
                | Syntax.Name "foldl" -> Syntax.Name operation
                | Syntax.Name "expectedValue" ->
                    let values =
                      if operation = "scanl" then
                        [ seed; middle; (final + if correct then 0 else 1) ]
                      else [ (final + if correct then 0 else 1) ]
                    in
                    if operation = "scanl" then
                      Syntax.Vector
                        (List.map
                           (fun n -> Syntax.expr source.span (Syntax.Number (number n)))
                           values)
                    else Syntax.Number (number (List.hd values))
                | Syntax.Name name when List.mem_assoc name bindings ->
                    Syntax.Number (number (List.assoc name bindings))
                | Syntax.Call (f, args) -> Syntax.Call (expression f, List.map expression args)
                | Syntax.Binary (op, a, b) -> Syntax.Binary (op, expression a, expression b)
                | Syntax.Vector values -> Syntax.Vector (List.map expression values)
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
              (Prove.success report = correct)
              (Printf.sprintf "callback fold differs from independent affine table: %d %s" sample
                 operation))
          [ true; false ])
      [ "foldl"; "foldr"; "scanl" ]
  done

let execution_models () =
  let admitted =
    checked
      "fun left[n:Nat](xs:Array[Integer,n],seed:Integer) => (r:Integer)do let offset:Integer=2 let \
       f=fun(a:Integer,x:Integer)=>3*a-x+offset return foldl(f,seed,xs)end fun \
       right[n:Nat](xs:Array[Integer,n],seed:Integer) => (r:Integer)do let \
       f=fun(a:Integer,x:Integer)=>3*a-x+2 return foldr(f,seed,xs)end fun \
       scan[n:Nat](xs:Array[Integer,n],seed:Integer) => exists k:Nat.(r:Array[Integer,k])do let \
       f=fun(a:Integer,x:Integer)=>3*a-x+2 return scanl(f,seed,xs)end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x45584543; 0x464f4c44 |] in
  let value n = Interpret.Num (Syntax.Integer, Z.of_int n) in
  for sample = 0 to 83 do
    let input = List.init (sample mod 7) (fun _ -> Random.State.int random 23 - 11) in
    let seed = Random.State.int random 19 - 9 in
    let left = List.fold_left (fun a x -> (3 * a) - x + 2) seed input in
    let right = List.fold_right (fun x a -> (3 * x) - a + 2) input seed in
    let scan =
      List.mapi
        (fun count _ ->
          List.filteri (fun index _ -> index < count) input
          |> List.fold_left (fun a x -> (3 * a) - x + 2) seed)
        (seed :: input)
    in
    List.iter
      (fun (entry, expected) ->
        ensure
          (Interpret.run admitted ~entry
             [ Interpret.Vector (Array.of_list (List.map value input)); value seed ]
          = Ok expected)
          "callback fold differs from independent affine sequence model")
      [
        ("left", value left);
        ("right", value right);
        ("scan", Interpret.Vector (Array.of_list (List.map value scan)));
      ]
  done

let state_domains () =
  List.iter
    (fun source ->
      let syntax = Syntax.parse ~file:"callback-fold-state.l" source in
      let admitted = successful (checked source) in
      ensure
        (Interpret.run admitted ~entry:"main" [] = Ok (Interpret.Num (Syntax.Nat, Z.zero)))
        "fold postcondition changed entry snapshot";
      native admitted (Ok "0");
      let functions =
        List.map
          (fun (f : Syntax.function_decl) ->
            if f.name = "main" then
              { f with ensures = [ Syntax.expr f.span (Syntax.Boolean false) ] }
            else f)
          syntax.functions
      in
      ensure
        (not (Prove.success (Prove.run (Elaborate.check { syntax with functions }))))
        "fold postcondition domains made reachable exit inconsistent")
    [
      "fun wipe(b:borrow Buffer[Nat],f:fn(Nat,Nat)->Nat)requires f(0,3)==7 requires \
       bufferLength(b)==1 ensures bufferLength(b)==0 ensures foldl(f,size(iota(0)),[3])==7 and \
       old(bufferValues(b))[0]==old(bufferValues(b))[0]do bufferTruncate(b,0)end fun \
       main() => (r:Nat)ensures r==0 do let f=fun(a:Nat,x:Nat)=>a+x+4 buffer b:Nat capacity 1 do \
       assert tryAppend(b,[3]) wipe(b,f) return bufferLength(b)end end";
      "fun wipe[e:Fail[Nat]](b:borrow Buffer[Nat],f:fn(Nat,Nat)->Nat) => (r:Nat)effects {e} \
       requires f(0,3)==7 requires bufferLength(b)==1 ensures false fails code:Nat ensures \
       foldl(f,size(iota(0)),[3])==7 and code==7 and bufferLength(b)==0 and \
       old(bufferValues(b))[0]==old(bufferValues(b))[0]do bufferTruncate(b,0)return perform \
       e.fail(7)end fun main() => (r:Nat)ensures r==0 do let f=fun(a:Nat,x:Nat)=>a+x+4 buffer \
       b:Nat capacity 1 do assert tryAppend(b,[3]) let caught=handle e:Fail[Nat]in \
       wipe[e](b,f)with return value=>value fail(code)=>code end assert caught==7 return \
       bufferLength(b)end end";
    ]

let () =
  List.iter (fun source -> ignore (successful (checked source))) good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source)
    bad;
  finite_models ();
  execution_models ();
  state_domains ();
  let program = L_language.Modules.load ~file:"../examples/callback_folds.l" |> Elaborate.check in
  let admitted = successful program in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "callback fold replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-54" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old callback fold report replayed";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "main" && List.mem "contract:CallbackFolds::prefixes" goal.dependencies)
       report.goals)
    "imported callback fold dependency";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         List.mem "trusted pure callback rules" goal.dependencies
         && List.mem "trusted ordered fold and scan rules" goal.dependencies)
       report.goals)
    "callback fold trusted dependencies";
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "(19,19,[0,7,19])"
    | _ -> false)
    "callback fold example interpreter";
  native admitted (Ok "(19,19,[0,7,19])");
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      ensure
        (match (Interpret.run admitted ~entry:"main" [], expected) with
        | Ok value, Ok expected -> Interpret.display value = expected
        | Error error, Error prefix -> String.starts_with ~prefix error.message
        | _ -> false)
        "callback fold interpreter boundary";
      native admitted expected)
    [
      ( "fun left(f:fn(I64,I64)->I64) => (r:I64)do return foldl(f,7,[3,11])end fun \
         right(f:fn(I64,I64)->I64) => (r:I64)do return foldr(f,7,[3,11])end fun \
         main() => (r:(I64,I64))do let f=fun(a:I64,x:I64)=>a-x return (left(f),right(f))end",
        Ok "(-7,-1)" );
      ( "fun use(f:fn(I64,I64)->I64) => (r:Array[I64,3])do return scanl(f,0,[3,11])end fun \
         main() => (r:Array[I64,3])do let offset:I64=7 return use(fun(a:I64,x:I64)=>a-x+offset)end",
        Ok "[0,4,0]" );
      ( "fun use(f:fn(I64,I64)->I64) => (r:Array[I64,3])do return scanl(f,0,[3,11])end fun \
         main() => (r:Array[I64,3])do return use(fun(a:I64,x:I64)=>if x==11 then 1/0 else 7 end)end",
        Error "DivisionByZero" );
      ( "fun use(f:fn(I64,I64)->I64) => (r:I64)do return foldl(f,9223372036854775807,[1])end fun \
         main() => (r:I64)do return use(fun(a:I64,x:I64)=>(a+x)-x)end",
        Error "Overflow" );
      ( "fun use(f:fn(I64,I64)->I64) => (r:I64)do return foldl(f,7,[])end fun \
         main() => (r:I64)ensures r==7 do return use(fun(a:I64,x:I64)=>1/0)end",
        Ok "7" );
      ( "fun use(f:fn(Bytes,Nat)->Bytes) => exists n:Nat.(r:Array[Array[Nat,2],n])do return \
         scanl(f,iota(2),[0])end fun main() => exists n:Nat.(r:Array[Array[Nat,2],n])do return \
         use(fun(a:Array[Nat,2],x:Nat)=>take(3,iota(3)))end",
        Error "ShapeMismatch" );
    ];
  let rejected =
    [
      "fun use(f:fn(I64,I64)->I64)requires foldl(f,0,[3,11])==7 do end fun main()do \
       use(fun(a:I64,x:I64)=>if x==11 then 1/0 else 7 end)end";
      "fun use(f:fn(I64,I64)->I64)requires foldl(f,9223372036854775807,[1])==9223372036854775807 do \
       end fun main()do use(fun(a:I64,x:I64)=>(a+x)-x)end";
      "fun use(f:fn(I64,I64)->I64)requires f(0,3)==7 requires f(7,11)==19 do end fun main()do \
       use(fun(a:I64,x:I64)=>if x==11 then 20 else 7 end)end";
      "fun use(f:fn(Bytes,Nat)->Bytes)requires size(scanl(f,iota(2),[0]))==2 do end fun main()do \
       use(fun(a:Array[Nat,2],x:Nat)=>take(1,iota(2)))end";
    ]
  in
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) "bad callback fold call proved";
      ensure
        (try
           ignore (Prove.admit program);
           false
         with Diagnostic.Error _ -> true)
        "bad callback fold call admitted")
    rejected;
  List.iter
    (fun source ->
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
                    "bad callback fold admitted by CLI")
                [
                  [ "check"; path ];
                  [ "run"; path ];
                  [ "build"; path; "-o"; output ];
                  [ "build"; path; "--development"; "-o"; output ];
                ])))
    rejected;
  Printf.printf "%d callback fold, behavior, domain, model, replay, and native checks passed\n"
    !checks
