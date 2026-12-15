open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"callback-contracts.l" source

let successful program =
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (goal : Prove.evidence) ->
        if not (Prove.proved goal) then
          Printf.eprintf "%s: %s: %s\n%!" goal.subject goal.goal
            (Yojson.Basic.to_string (Prove.expression_json goal.proposition)))
      report.goals;
  ensure (Prove.success report) "callback proof failed";
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-callback-contracts-" suffix in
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

let native ?(entry = "main") admitted expected =
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry;
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = expected && errors = "")
        ("callback native result: " ^ result ^ errors))

let good =
  [
    "fun bound(f:fn(Nat) -> Nat,n:Nat,k:Nat) => (r:Nat)requires k<n requires forall i in iota(n). \
     f(i)>=i+3 ensures r>=k+3 do return f(k)end";
    "fun zero(f:fn() -> Nat) => (r:Nat)requires f()==7 ensures r==7 do return f()end fun \
     main() => (r:Nat)ensures r==7 do return zero(fun()=>7)end";
    "fun two(f:fn(Nat,Nat) -> Nat,a:Nat,b:Nat) => (r:Nat)requires f(a,b)==a*3+b ensures r==a*3+b \
     do return f(a,b)end fun main() => (r:Nat)ensures r==13 do return \
     two(fun(x:Nat,y:Nat)=>x*3+y,2,7)end";
    "fun bit(f:fn(Nat) -> Bool) => (r:Bool)requires f(0)ensures r do return f(0)end fun \
     main() => (r:Bool)ensures r do return bit(fun(i:Nat)=>i==0)end";
    "fun use(f:fn(Nat) -> Nat) => (r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fun \
     main() => (r:Nat)ensures r==7 do let saved=(fun(i:Nat)=>i+7,3) return use(saved.0)end";
    "record Box do callback:fn(Nat) -> Nat end fun use(f:fn(Nat) -> Nat) => (r:Nat)requires f(0)==7 \
     ensures r==7 do return f(0)end fun main() => (r:Nat)ensures r==7 do let \
     saved=Box{callback=fun(i:Nat)=>i+7} return use(saved.callback)end";
    "fun use(f:fn(Nat) -> Nat) => (r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fun \
     main() => (r:Nat)ensures r==7 do let saved=[fun(i:Nat)=>i+7] return use(saved[0])end";
    "fun use(f:fn(Nat) -> Nat) => (r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fun \
     main() => (r:Nat)ensures r==7 do return use((fun()=>fun(i:Nat)=>i+7)())end";
    "fun use(f:fn(Bytes) -> Nat,xs:Bytes) => (r:Nat)requires f(xs)==7 ensures r==7 do return \
     f(xs)end fun main() => (r:Nat)ensures r==7 do return use(fun(xs:Array[Nat,2])=>7,[3,7])end";
    "fun result(f:fn(Nat) -> Bytes) => (r:Array[Nat,2])requires size(f(0))==2 ensures r==f(0)do return \
     f(0)end fun main() => (r:Array[Nat,2])ensures r==[3,7]do return result(fun(i:Nat)=>[3,7])end";
    "fun use(f:fn(Nat) -> Nat) => (r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fun \
     forward(f:fn(Nat) -> Nat) => (r:Nat)requires f(0)==7 ensures r==7 do return use(f)end";
    "fun compare(f:fn(Nat) -> Nat,g:fn(Nat) -> Nat,i:Nat)requires f(i)==7 requires g(i)==11 ensures \
     f(i)+g(i)==18 do end";
    "fun short(f:fn(Nat) -> Bool)requires f(0)ensures f(0) or 1/0==0 do end";
    "fun first(f:fn(Nat) -> Nat)requires exists i in iota(2). f(i)==7 ensures f(0)==f(0)do end";
    "fun make() => (r:fn(Nat) -> Nat)ensures r(0)==7 do return fun(i:Nat)=>i+7 end fun use(f:fn(Nat) -> \
     Nat) => (r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fun \
     main() => (r:Nat)ensures r==7 do return use(make())end";
    "fun main() => (r:Nat)ensures r==11 do var f:fn(Nat) -> Nat=fun(i:Nat)=>i+7 have f(0)==7 by \
     arithmetic f:=fun(i:Nat)=>i+11 return f(0)end";
    "fun congruence(f:fn(Nat) -> Nat,a:Nat,b:Nat)requires a==b requires f(a)==7 ensures f(b)==7 do end";
    "fun use(f:fn(I64) -> I64,x:I64) => (r:I64)requires f(x)==x ensures r==x do return f(x)end fun \
     main() => (r:I64)ensures r==7 do return use(fun(x:I64)=>(x+1)-1,7)end";
  ]

let bad =
  [
    "fun missing(f:fn(Nat) -> Nat,i:Nat)ensures f(i)==f(i)do end";
    "fun wrong(f:fn(Nat) -> Nat)requires f(0)==7 ensures f(1)==7 do end";
    "fun wrong(f:fn(Nat) -> Nat,g:fn(Nat) -> Nat)requires f(0)==7 ensures g(0)==7 do end";
    "fun wrong(f:fn(Nat,Nat) -> Nat)requires f(2,7)==13 ensures f(7,2)==13 do end";
    "fun outside(f:fn(Nat) -> Nat,n:Nat)requires forall i in iota(n). f(i)==7 ensures f(n)==7 do end";
    "fun unknown(f:fn(Nat) -> Nat) => (r:Nat)ensures r==7 do return f(0)end";
    "total fun unknown(f:fn(Nat) -> Nat) => (r:Nat)requires f(0)==7 ensures r==7 do return f(0)end";
    "fun later(f:fn(Nat) -> Nat)requires exists i in iota(2). f(i)==7 ensures f(1)==f(1)do end";
    "fun stale() => (r:Nat)ensures r==7 do var f:fn(Nat) -> Nat=fun(i:Nat)=>i+7 have f(0)==7 by \
     arithmetic f:=fun(i:Nat)=>i+11 return f(0)end";
  ]

let rejected_calls =
  [
    "fun use(f:fn(Nat) -> Nat)requires f(0)==7 do end fun main()do use(fun(i:Nat)=>8)end";
    "fun use(f:fn(Nat) -> I64)requires f(0)==0 do end fun main()do use(fun(i:Nat)=> \
     (9223372036854775807+1)-(9223372036854775807+1))end";
    "fun use(f:fn(Nat) -> Nat)requires f(0)==0 do end fun main()do let xs:Array[Nat,2]=[3,7] \
     use(fun(i:Nat)=>xs[2]-xs[2])end";
    "fun use(f:fn(Nat) -> Nat)requires forall i in iota(3). f(i)==i+3 do end fun main()do \
     use(fun(i:Nat)=>if i==2 then 1/0 else i+3 end)end";
    "fun use(f:fn() -> Nat)requires f()==0 do end fun main()do use(fun()=>1/0)end";
    "fun use(f:fn(Bytes) -> Nat,xs:Bytes)requires f(xs)==7 do end fun main()do \
     use(fun(xs:Array[Nat,2])=>7,[3])end";
    "fun use(f:fn(I64) -> I64)requires f(1/0)==7 do end fun main()do use(fun(i:I64)=>7)end";
    "fun use(f:fn(Nat) -> Nat)requires f(0)==7 do end fun main()do let saved:Array[fn(Nat) -> \
     Nat,1]=[fun(i:Nat)=>1/0] use(saved[0])end";
    "fun make() => (r:fn(Nat) -> Nat)ensures r(0)==7 do return fun(i:Nat)=>8 end fun use(f:fn(Nat) -> \
     Nat)requires f(0)==7 do end fun main()do use(make())end";
    "fun use(f:fn(I64) -> I64)requires f(0)==0 do end fun main()do let saved:(fn(I64) -> \
     I64,Nat)=(fun(i:I64)=>(9223372036854775807+1)-(9223372036854775807+1),3) use(saved.0)end";
    "record Box do callback:fn(I64) -> I64 end fun use(f:fn(I64) -> I64)requires f(0)==0 do end fun main()do \
     let saved=Box{callback=fun(i:I64)=>(9223372036854775807+1)-(9223372036854775807+1)} \
     use(saved.callback)end";
  ]

let independent_model () =
  let syntax =
    Syntax.parse ~file:"callback-model.l"
      "fun use(f:fn(Nat) -> Nat,n:Nat,k:Nat) => (r:Nat)requires k<n requires forall i in iota(n). \
       f(i)==i+7 ensures r==k+7 do return f(k)end fun main(n:Nat,k:Nat) => (r:Nat)requires k<n \
       ensures r==k+7 do let offset:Nat=7 let f=fun(i:Nat)=>i+offset return use(f,n,k)end"
  in
  let program = Elaborate.check syntax |> successful in
  for length = 1 to 6 do
    for index = 0 to length - 1 do
      let arguments =
        List.map (fun n -> Interpret.Num (Syntax.Nat, Z.of_int n)) [ length; index ]
      in
      ensure
        (Interpret.run program ~entry:"main" arguments
        = Ok (Interpret.Num (Syntax.Nat, Z.of_int (index + 7))))
        "callback result differs from independent addition model"
    done
  done

let state_domains () =
  List.iter
    (fun source ->
      let syntax = Syntax.parse ~file:"callback-state-domains.l" source in
      let admitted = successful (checked source) in
      ensure
        (Interpret.run admitted ~entry:"main" [] = Ok (Interpret.Num (Syntax.Nat, Z.zero)))
        "postcondition domain changed the entry snapshot";
      native admitted "0";
      let functions =
        List.map
          (fun (fn : Syntax.function_decl) ->
            if fn.name = "main" then
              { fn with ensures = [ Syntax.expr fn.span (Syntax.Boolean false) ] }
            else fn)
          syntax.functions
      in
      ensure
        (not (Prove.success (Prove.run (Elaborate.check { syntax with functions }))))
        "old postcondition domains made a reachable exit inconsistent")
    [
      "fun wipe(b:borrow Buffer[Nat],f:fn(Nat) -> Nat)requires f(0)==7 requires bufferLength(b)==1 \
       ensures bufferLength(b)==0 ensures f(0)==7 and \
       old(bufferValues(b))[0]==old(bufferValues(b))[0]do bufferTruncate(b,0)end fun \
       main() => (r:Nat)ensures r==0 do let f:fn(Nat) -> Nat=fun(i:Nat)=>7 buffer b:Nat capacity 1 \
       do assert tryAppend(b,[3]) wipe(b,f) return bufferLength(b)end end";
      "fun wipe[e:Fail[Nat]](b:borrow Buffer[Nat],f:fn(Nat) -> Nat) => (r:Nat)effects {e} requires \
       f(0)==7 requires bufferLength(b)==1 ensures false fails code:Nat ensures f(0)==7 and \
       code==7 and bufferLength(b)==0 and old(bufferValues(b))[0]==old(bufferValues(b))[0]do \
       bufferTruncate(b,0)return perform e.fail(7)end fun main() => (r:Nat)ensures r==0 do let \
       f:fn(Nat) -> Nat=fun(i:Nat)=>7 buffer b:Nat capacity 1 do assert tryAppend(b,[3])let \
       caught=handle e:Fail[Nat] in wipe[e](b,f) with return value=>value fail(code)=>code end \
       assert caught==7 return bufferLength(b)end end";
    ]

let () =
  List.iter (fun source -> ignore (successful (checked source))) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  List.iter
    (fun source ->
      let program = checked source in
      ensure
        (try
           ignore (Prove.admit program);
           false
         with Diagnostic.Error _ -> true)
        "invalid concrete callback admitted")
    rejected_calls;
  independent_model ();
  state_domains ();
  let program =
    L_language.Modules.load ~file:"../examples/callback_contracts.l" |> Elaborate.check
  in
  let admitted = successful program in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "callback replay";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) -> List.mem "trusted pure callback rules" goal.dependencies)
       report.goals)
    "callback evidence dependency missing";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "main" && List.mem "contract:CallbackContracts::shifted" goal.dependencies)
       report.goals)
    "returned callback lost its public contract dependency";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-49" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old callback rules replayed";
  ensure
    (Interpret.run admitted ~entry:"main" [] = Ok (Interpret.Num (Syntax.Nat, Z.of_int 17)))
    "callback source interpreter";
  native admitted "17";
  List.iter
    (fun (entry, expected) ->
      ensure
        (match Interpret.run admitted ~entry [] with
        | Ok value -> Interpret.display value = expected
        | _ -> false)
        "callback array entry interpreter";
      native ~entry admitted expected)
    [ ("empty", "[]"); ("rows", "[3,4,5,6]") ];
  List.iter
    (fun (source, expected) ->
      let admitted = successful (checked source) in
      ensure
        (match Interpret.run admitted ~entry:"main" [] with
        | Ok value -> Interpret.display value = expected
        | _ -> false)
        "callback native case interpreter";
      native admitted expected)
    [
      (List.nth good 1, "7");
      (List.nth good 2, "13");
      (List.nth good 4, "7");
      (List.nth good 8, "7");
      (List.nth good 9, "[3,7]");
    ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () -> output_string channel (List.nth rejected_calls 1));
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"has an unproved precondition; execution rejected"
                     errors)
                "callback admission differs by CLI mode")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d pure callback contract, capture, domain, replay, and native checks passed\n"
    !checks
