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
    "fn bound(f:Nat -> Nat,n:Nat,k:Nat)returns(r:Nat)requires k<n requires forall i in iota(n). \
     f(i)>=i+3 ensures r>=k+3 do return f(k)end";
    "fn zero(f:() -> Nat)returns(r:Nat)requires f()==7 ensures r==7 do return f()end fn \
     main()returns(r:Nat)ensures r==7 do return zero(fn()=>7)end";
    "fn two(f:(Nat,Nat) -> Nat,a:Nat,b:Nat)returns(r:Nat)requires f(a,b)==a*3+b ensures r==a*3+b \
     do return f(a,b)end fn main()returns(r:Nat)ensures r==13 do return \
     two(fn(x:Nat,y:Nat)=>x*3+y,2,7)end";
    "fn bit(f:Nat -> Bool)returns(r:Bool)requires f(0)ensures r do return f(0)end fn \
     main()returns(r:Bool)ensures r do return bit(fn(i:Nat)=>i==0)end";
    "fn use(f:Nat -> Nat)returns(r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fn \
     main()returns(r:Nat)ensures r==7 do let saved=(fn(i:Nat)=>i+7,3) return use(saved.0)end";
    "record Box do callback:Nat -> Nat end fn use(f:Nat -> Nat)returns(r:Nat)requires f(0)==7 \
     ensures r==7 do return f(0)end fn main()returns(r:Nat)ensures r==7 do let \
     saved=Box{callback=fn(i:Nat)=>i+7} return use(saved.callback)end";
    "fn use(f:Nat -> Nat)returns(r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fn \
     main()returns(r:Nat)ensures r==7 do let saved=[fn(i:Nat)=>i+7] return use(saved[0])end";
    "fn use(f:Nat -> Nat)returns(r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fn \
     main()returns(r:Nat)ensures r==7 do return use((fn()=>fn(i:Nat)=>i+7)())end";
    "fn use(f:Bytes -> Nat,xs:Bytes)returns(r:Nat)requires f(xs)==7 ensures r==7 do return \
     f(xs)end fn main()returns(r:Nat)ensures r==7 do return use(fn(xs:Nat[2])=>7,[3,7])end";
    "fn result(f:Nat -> Bytes)returns(r:Nat[2])requires size(f(0))==2 ensures r==f(0)do return \
     f(0)end fn main()returns(r:Nat[2])ensures r==[3,7]do return result(fn(i:Nat)=>[3,7])end";
    "fn use(f:Nat -> Nat)returns(r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fn \
     forward(f:Nat -> Nat)returns(r:Nat)requires f(0)==7 ensures r==7 do return use(f)end";
    "fn compare(f:Nat -> Nat,g:Nat -> Nat,i:Nat)requires f(i)==7 requires g(i)==11 ensures \
     f(i)+g(i)==18 do end";
    "fn short(f:Nat -> Bool)requires f(0)ensures f(0) or 1/0==0 do end";
    "fn first(f:Nat -> Nat)requires exists i in iota(2). f(i)==7 ensures f(0)==f(0)do end";
    "fn make()returns(r:Nat -> Nat)ensures r(0)==7 do return fn(i:Nat)=>i+7 end fn use(f:Nat -> \
     Nat)returns(r:Nat)requires f(0)==7 ensures r==7 do return f(0)end fn \
     main()returns(r:Nat)ensures r==7 do return use(make())end";
    "fn main()returns(r:Nat)ensures r==11 do var f:Nat -> Nat=fn(i:Nat)=>i+7 have f(0)==7 by \
     arithmetic f:=fn(i:Nat)=>i+11 return f(0)end";
    "fn congruence(f:Nat -> Nat,a:Nat,b:Nat)requires a==b requires f(a)==7 ensures f(b)==7 do end";
    "fn use(f:I64 -> I64,x:I64)returns(r:I64)requires f(x)==x ensures r==x do return f(x)end fn \
     main()returns(r:I64)ensures r==7 do return use(fn(x:I64)=>(x+1)-1,7)end";
  ]

let bad =
  [
    "fn missing(f:Nat -> Nat,i:Nat)ensures f(i)==f(i)do end";
    "fn wrong(f:Nat -> Nat)requires f(0)==7 ensures f(1)==7 do end";
    "fn wrong(f:Nat -> Nat,g:Nat -> Nat)requires f(0)==7 ensures g(0)==7 do end";
    "fn wrong(f:(Nat,Nat) -> Nat)requires f(2,7)==13 ensures f(7,2)==13 do end";
    "fn outside(f:Nat -> Nat,n:Nat)requires forall i in iota(n). f(i)==7 ensures f(n)==7 do end";
    "fn unknown(f:Nat -> Nat)returns(r:Nat)ensures r==7 do return f(0)end";
    "total fn unknown(f:Nat -> Nat)returns(r:Nat)requires f(0)==7 ensures r==7 do return f(0)end";
    "fn later(f:Nat -> Nat)requires exists i in iota(2). f(i)==7 ensures f(1)==f(1)do end";
    "fn stale()returns(r:Nat)ensures r==7 do var f:Nat -> Nat=fn(i:Nat)=>i+7 have f(0)==7 by \
     arithmetic f:=fn(i:Nat)=>i+11 return f(0)end";
  ]

let rejected_calls =
  [
    "fn use(f:Nat -> Nat)requires f(0)==7 do end fn main()do use(fn(i:Nat)=>8)end";
    "fn use(f:Nat -> I64)requires f(0)==0 do end fn main()do use(fn(i:Nat)=> \
     (9223372036854775807+1)-(9223372036854775807+1))end";
    "fn use(f:Nat -> Nat)requires f(0)==0 do end fn main()do let xs:Nat[2]=[3,7] \
     use(fn(i:Nat)=>xs[2]-xs[2])end";
    "fn use(f:Nat -> Nat)requires forall i in iota(3). f(i)==i+3 do end fn main()do \
     use(fn(i:Nat)=>if i==2 then 1/0 else i+3 end)end";
    "fn use(f:() -> Nat)requires f()==0 do end fn main()do use(fn()=>1/0)end";
    "fn use(f:Bytes -> Nat,xs:Bytes)requires f(xs)==7 do end fn main()do \
     use(fn(xs:Nat[2])=>7,[3])end";
    "fn use(f:I64 -> I64)requires f(1/0)==7 do end fn main()do use(fn(i:I64)=>7)end";
    "fn use(f:Nat -> Nat)requires f(0)==7 do end fn main()do let saved:Array[Nat -> \
     Nat,1]=[fn(i:Nat)=>1/0] use(saved[0])end";
    "fn make()returns(r:Nat -> Nat)ensures r(0)==7 do return fn(i:Nat)=>8 end fn use(f:Nat -> \
     Nat)requires f(0)==7 do end fn main()do use(make())end";
    "fn use(f:I64 -> I64)requires f(0)==0 do end fn main()do let saved:(I64 -> \
     I64,Nat)=(fn(i:I64)=>(9223372036854775807+1)-(9223372036854775807+1),3) use(saved.0)end";
    "record Box do callback:I64 -> I64 end fn use(f:I64 -> I64)requires f(0)==0 do end fn main()do \
     let saved=Box{callback=fn(i:I64)=>(9223372036854775807+1)-(9223372036854775807+1)} \
     use(saved.callback)end";
  ]

let independent_model () =
  let syntax =
    Syntax.parse ~file:"callback-model.l"
      "fn use(f:Nat -> Nat,n:Nat,k:Nat)returns(r:Nat)requires k<n requires forall i in iota(n). \
       f(i)==i+7 ensures r==k+7 do return f(k)end fn main(n:Nat,k:Nat)returns(r:Nat)requires k<n \
       ensures r==k+7 do let offset:Nat=7 let f=fn(i:Nat)=>i+offset return use(f,n,k)end"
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
      "fn wipe(b:borrow Buffer[Nat],f:Nat -> Nat)requires f(0)==7 requires bufferLength(b)==1 \
       ensures bufferLength(b)==0 ensures f(0)==7 and \
       old(bufferValues(b))[0]==old(bufferValues(b))[0]do bufferTruncate(b,0)end fn \
       main()returns(r:Nat)ensures r==0 do let f:Nat -> Nat=fn(i:Nat)=>7 buffer b:Nat capacity 1 \
       do assert tryAppend(b,[3]) wipe(b,f) return bufferLength(b)end end";
      "fn wipe[e:Fail[Nat]](b:borrow Buffer[Nat],f:Nat -> Nat)returns(r:Nat)effects {e} requires \
       f(0)==7 requires bufferLength(b)==1 ensures false fails code:Nat ensures f(0)==7 and \
       code==7 and bufferLength(b)==0 and old(bufferValues(b))[0]==old(bufferValues(b))[0]do \
       bufferTruncate(b,0)return perform e.fail(7)end fn main()returns(r:Nat)ensures r==0 do let \
       f:Nat -> Nat=fn(i:Nat)=>7 buffer b:Nat capacity 1 do assert tryAppend(b,[3])let \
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
