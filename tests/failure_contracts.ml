open L_language
open Harness

let checked = parse_and_check ~file:"failure-contracts.l"

let good =
  [
    "fun dimension[errors:Fail[Array[Nat,2]],n:Nat](xs:Array[Nat,n]) effects {errors} on errors.fail(error) ensures error==[n,n] do perform errors.fail([n,n]) end";
    "fun partial[e:Fail[Nat]](n:Nat) effects {e,trap} on e.fail(error) ensures true do perform \
     e.fail(n/0) end";
    "fun nested[e:Fail[Nat]](n:Nat) effects {e} on e.fail(error) ensures error==n do perform \
     e.fail(perform e.fail(n)) end";
    "fun forwarded[e:Fail[Nat]](b:borrow mut Buffer[Nat],value:Nat) effects {e} requires \
     bufferLength(b)<bufferCapacity(b) on e.fail(error) ensures \
     bufferValues(b)==concat(old(bufferValues(b)),[value]) do assert tryAppend(b,[value]) perform \
     e.fail(value) end fun caller[e:Fail[Nat]](b:borrow mut Buffer[Nat],value:Nat) effects {e} requires \
     bufferLength(b)<bufferCapacity(b) on e.fail(error) ensures \
     bufferValues(b)==concat(old(bufferValues(b)),[value]) do forwarded[e](b,value) end";
    "fun generic[A,e:Fail[A]](value:A) => (r:A) effects {e} on e.fail(error) ensures true do \
     return perform e.fail(value) end";
    "fun never[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} ensures r==n on e.fail(error) ensures \
     false do return n end";
    "fun fail[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} ensures false on e.fail(error) ensures error==n do return perform e.fail(n) end";
    "fun branch[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} ensures r==n on e.fail(error) ensures n==0 and error==9 do if n==0 then return perform e.fail(9) else return n end end";
    "fun scoped[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} on e.fail(error) ensures error==n do \
     let error:Nat=n return perform e.fail(error) end";
    "fun entry[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} on e.fail(error) ensures \
     error==old(n) do var value=n value:=n+1 return perform e.fail(n) end";
    "fun snap[e:Fail[Nat]](b:borrow mut Buffer[Nat],n:Nat) effects {e} requires \
     bufferLength(b)<bufferCapacity(b) on e.fail(error) ensures error==n and \
     bufferValues(b)==concat(old(bufferValues(b)),[n]) do assert tryAppend(b,[n]) perform \
     e.fail(n) end";
    "fun put[e:Fail[Nat]](xs:borrow mut MutSlice[Nat],i:Nat,n:Nat) effects {e} requires \
     i<viewLength(xs) on e.fail(error) ensures values(xs)==update(old(values(xs)),i,n) and error==n \
     do viewWrite(xs,i,n) perform e.fail(n) end";
    "fun payload[e:Fail[Bytes]](n:Nat) effects {e} on e.fail(error) ensures size(error)==n do \
     perform e.fail(iota(n)) end";
    "fun two[a:Fail[Nat],b:Fail[String]](n:Nat) effects {a,b} on a.fail(code) ensures code==n on b.fail(message) ensures message==\"zero\" and n==0 do if n==0 then perform b.fail(\"zero\") \
     else perform a.fail(n) end end";
    "fun same[a:Fail[Nat],b:Fail[Nat]](n:Nat) effects {a,b} on a.fail(code) ensures code==0 on b.fail(code) ensures code>0 do if \
     n==0 then perform a.fail(n) else perform b.fail(n) end end";
    "fun caught[e:Fail[Nat]]() => (r:Nat) effects {e} ensures r==3 on e.fail(error) ensures \
     false do return handle local:Fail[Nat] in perform local.fail(2) with return value=>value \
     fail(error)=>error+1 end end";
    "fun forwarded[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} on e.fail(error) ensures error==n \
     do return handle local:Fail[Nat] in perform local.fail(n) with return value=>value \
     fail(error)=>perform e.fail(error) end end";
    "fun fail[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} on e.fail(error) ensures error==n do \
     return perform e.fail(n) end fun forwarding[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} \
     on e.fail(message) ensures message==n do return fail[e](n) end";
    "fun fail[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} on e.fail(error) ensures error==n do \
     return perform e.fail(n) end fun main() => (r:Nat) ensures r==13 do return handle \
     e:Fail[Nat] in fail[e](13) with return value=>13 fail(error)=>error end end";
    "fun read[c:Reader[Nat]]() => (r:Nat) effects {c} do return perform c.get() end fun main() \
     => (r:Nat) ensures r==7 do return handle c:Reader[Nat] in read[c]() with return value=>7 \
     get(k) =>k(9) end end";
    "fun direct[e:Fail[Nat]](n:Nat) effects {e} on e.fail(error) ensures error==n do if n>0 then \
     perform e.fail(n) else perform e.fail(0) end end";
  ]

let bad =
  [
    "fun read[c:Reader[Nat]]() => (r:Nat) effects {c} do return perform c.get() end fun \
     indirect[e:Fail[Nat]]() => (r:Nat) effects {e} on e.fail(error) ensures false do return \
     handle c:Reader[Nat] in read[c]() with return value=>value get(k) =>k(perform \
     e.fail(7)) end end";
    "fun indirect[e:Fail[Nat]]() => (r:Nat) effects {e} on e.fail(error) ensures false do \
     return handle c:Reader[Nat] in perform c.get() with return value=>value get(k) =>k(perform e.fail(7)) end end";
    "fun hidden[e:Fail[Nat]](n:Nat) effects {e} on e.fail(error) ensures false do let \
     value:Result[Nat,Nat]=Ok(n) match value with Ok(x)=>perform e.fail(x) Err(x)=>0 end end";
    "fun main() => (r:Nat) ensures r==7 do let value:Result[Nat,Nat]=Ok(3) return handle \
     e:Fail[Nat] in match value with Ok(x)=>perform e.fail(x) Err(x)=>0 end with return x=>7 \
     fail(x)=>9 end end";
    "fun falseClaim[e:Fail[Nat]](n:Nat) effects {e} on e.fail(error) ensures false do perform \
     e.fail(n) end";
    "fun wrongPayload[e:Fail[Nat]](n:Nat) effects {e} on e.fail(error) ensures error==n+1 do perform \
     e.fail(n) end";
    "fun scope[e:Fail[Nat]]() => (r:Nat) effects {e} ensures r==1 on e.fail(error) ensures true \
     do perform e.fail(3) return 0 end fun main() => (r:Nat) ensures r==1 do return handle \
     e:Fail[Nat] in scope[e]() with return value=>value fail(error)=>0 end end";
    "fun unknown[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} on e.fail(error) ensures error==n \
     do return perform e.fail(n+1) end fun main() => (r:Nat) ensures r==3 do return handle \
     e:Fail[Nat] in unknown[e](3) with return value=>3 fail(error)=>error end end";
    "fun unknown[e:Fail[Nat]](n:Nat) => (r:Nat) effects {e} do return perform e.fail(n) end fun \
     main() => (r:Nat) ensures r==3 do return handle e:Fail[Nat] in unknown[e](3) with return \
     value=>3 fail(error)=>error end end";
    "fun bounds[e:Fail[Bytes]](values:Bytes) effects {e} on e.fail(error) ensures \
     error[0]==error[0] do perform e.fail(values) end";
    "fun oldBounds[e:Fail[Nat],n:Nat](values:Array[Nat,n]) effects {e} on e.fail(error) ensures \
     old(values[0])==old(values[0]) do perform e.fail(0) end";
    "fun stale[e:Fail[Nat]](b:borrow mut Buffer[Nat],n:Nat) effects {e} on e.fail(error) ensures \
     bufferValues(b)==old(bufferValues(b)) do tryAppend(b,[n]) perform e.fail(n) end";
    "fun negative[e:Fail[Nat]](n:Nat) effects {e} on e.fail(error) ensures n>0 do perform e.fail(n) \
     end";
    "fun uninspected[e:Fail[Nat]](n:Nat) effects {e} on e.fail(error) ensures false do let \
     result:Result[Nat,Nat]=Ok(n) match result with Ok(value)=>perform e.fail(value) \
     Err(message)=>0 end end";
  ]

let rejected =
  [
    "fun oldError[e:Fail[Nat]]() effects {e} on e.fail(error) ensures old(error)==error do end";
    "fun absent() on missing.fail(error) ensures true do end";
    "fun wrong[e:Fail[Nat]]() effects {e} on e.missing(error) ensures true do end";
    "fun shadow[e:Fail[Nat]](error:Nat) effects {e} on e.fail(error) ensures true do end";
    "fun result[e:Fail[Nat]]() => (r:Nat) effects {e} on e.fail(error) ensures r==error do \
     return 0 end";
    "fun bad[e:Fail[Nat]]() effects {e} on e.fail(error) ensures error do end";
    "fun duplicate[e:Fail[Nat]]() effects {e} on e.fail(a) ensures true on e.fail(b) ensures true do \
     end";
    "fun mutable[e:Fail[Nat]](b:borrow mut Buffer[Nat]) effects {e} on e.fail(error) ensures \
     tryAppend(b,[1]) do end";
    "fun effect[e:Fail[Nat]]() effects {e} on e.fail(error) ensures perform e.fail(0) do end";
  ]

let () =
  List.iteri
    (fun index source ->
      let program = checked source in
      let report = Prove.run program in
      ensure (Prove.success report)
        (Printf.sprintf "failure-contract positive %d: %s" index
           (Yojson.Basic.to_string (Prove.json program report))))
    good;
  List.iteri
    (fun index source ->
      let program = checked source in
      ensure
        (not (Prove.success (Prove.run program)))
        (Printf.sprintf "proved false failure-contract %d" index))
    bad;
  List.iteri
    (fun index source ->
      try
        ignore (checked source);
        failwith (Printf.sprintf "accepted invalid failure clause %d" index)
      with Diagnostic.Error _ -> incr checks)
    rejected;
  let unproved =
    checked
      "fun fail[e:Fail[Nat]]() => (r:Nat) effects {e} ensures false on e.fail(error) ensures \
       error==7 do return perform e.fail(9) end fun main() => (r:Nat) do let result:Nat=handle \
       errors:Fail[Nat] in fail[errors]() with return value=>7 fail(error)=>error end have \
       result==7 by arithmetic return result end"
  in
  ensure
    (rejects (fun () -> Prove.admit unproved))
    "unproved failure contract supplied an erased claim";
  let example = read "../examples/failure_contracts.l" |> checked in
  let report = Prove.run example in
  ensure (Prove.success report) "failure-contract example proof";
  let json = Prove.json example report in
  ensure (Prove.replay example json) "failure-contract replay";
  let projection = Facts.project example in
  List.iter
    (fun (fn : Core.function_decl) ->
      List.iter
        (fun ((_, (binder : Core.binding)), condition) ->
          ensure
            (not
               (List.exists
                  (fun (fact : Facts.fact) ->
                    fact.relation = "Node"
                    && match fact.fields with id :: _ -> id = condition.Core.id | _ -> false)
                  projection.facts))
            "failure specification entered runtime facts";
          ensure
            (not
               (List.exists
                  (fun (symbol : Facts.symbol) ->
                    symbol.category = "binding" && symbol.id = binder.uid)
                  projection.symbols))
            "failure specification binder entered runtime facts")
        fn.operation_conditions)
    (Core.functions example);
  let stale =
    match json with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (k, v) -> (k, if k = "rules_version" then `String "l-rules-21" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example stale)) "failure-contract old rules replayed";
  let admitted = Prove.admit example in
  ensure (matches (Ok "7") (interpreted admitted)) "failure-contract interpreter";
  ensure (matches (Ok "7") (native admitted)) "failure-contract sanitized native";
  let state =
    checked
      "fun appendFail[e:Fail[Nat]](b:borrow mut Buffer[Nat],value:Nat) effects {e} requires \
       bufferLength(b)<bufferCapacity(b) ensures false on e.fail(error) ensures error==value and \
       bufferValues(b)==concat(old(bufferValues(b)),[value]) do assert tryAppend(b,[value]) \
       perform e.fail(value) end fun main() => (r:Bytes) ensures r==[3,17] do buffer b:Nat \
       capacity 2 do assert tryAppend(b,[3]) return handle errors:Fail[Nat] in \
       appendFail[errors](b,17) with return x=>[] fail(error)=>bufferValues(b) end end end"
  in
  ensure (Prove.success (Prove.run state)) "exceptional buffer state propagates to handler";
  let state = Prove.admit state in
  ensure (matches (Ok "[3,17]") (interpreted state)) "exceptional buffer interpreter";
  ensure (matches (Ok "[3,17]") (native state)) "exceptional buffer native";
  let slices =
    checked
      "fun putFail[e:Fail[Nat]](xs:borrow mut MutSlice[Nat],value:Nat) effects {e} requires \
       viewLength(xs)>0 ensures false on e.fail(error) ensures \
       values(xs)==update(old(values(xs)),0,value) and error==value do viewWrite(xs,0,value) \
       perform e.fail(value) end fun main() => (r:Array[Nat,4]) ensures r==[2,19,11,13] do var \
       xs:Array[Nat,4]=[2,7,11,13] borrow splitMut(xs,1) as (left,right) do handle errors:Fail[Nat] in \
       putFail[errors](right,19) with return x=>0 fail(error)=>0 end end return xs end"
  in
  ensure (Prove.success (Prove.run slices)) "exceptional slice state and disjoint frame";
  let slices = Prove.admit slices in
  ensure (matches (Ok "[2,19,11,13]") (interpreted slices)) "exceptional slice interpreter";
  ensure (matches (Ok "[2,19,11,13]") (native slices)) "exceptional slice native";
  let failure_order =
    checked
      "fun main() => (r:Nat) do return handle errors:Fail[Nat] in perform errors.fail(1/0) \
       with return value=>value fail(message)=>7 end end"
    |> Prove.admit
  in
  ensure
    (matches (Error "DivisionByZero") (interpreted failure_order))
    "payload failure before dispatch interpreter";
  ensure
    (matches (Error "DivisionByZero") (native failure_order))
    "payload failure before dispatch native";
  let models =
    checked
      "fun scenario(n:Nat) => (r:Nat) do return handle outside:Fail[Nat] in (handle \
       inside:Fail[Nat] in if n<4 then perform outside.fail(n+11) else perform inside.fail(n+3) \
       end with return x=>x fail(error)=>error*2 end)+1 with return x=>x fail(error)=>error+100 \
       end end fun main() => (r:Array[Nat,8]) do return \
       [scenario(0),scenario(1),scenario(2),scenario(3),scenario(4),scenario(5),scenario(6),scenario(7)] \
       end"
    |> Prove.admit
  in
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
  for n = 0 to 63 do
    let expected = if n < 4 then n + 111 else ((n + 3) * 2) + 1 in
    match Interpret.run models ~entry:"scenario" [ nat n ] with
    | Ok actual ->
        ensure (Interpret.equal actual (nat expected)) "independent abortive routing model"
    | Error error -> failwith error.message
  done;
  ensure (matches (Ok "[111,112,113,114,15,17,19,21]") (native models)) "independent routing native";
  with_file ".l" (fun path ->
      write path
        "fun fail[e:Fail[Nat]]() effects {e} on e.fail(error) ensures false do perform e.fail(3) end \
         fun main() => (r:Nat) do return handle e:Fail[Nat] in fail[e]() with return x=>7 \
         fail(error)=>9 end end";
      List.iter
        (fun arguments ->
          let status, _, _ = execute "../bin/main.exe" (arguments @ [ path ]) in
          ensure (status <> Unix.WEXITED 0) "false failure contract accepted by CLI proof/build")
        [ [ "prove" ]; [ "run" ]; [ "build" ] ];
      List.iter
        (fun arguments ->
          let status, output, errors = execute "../bin/main.exe" ("run" :: path :: arguments) in
          ensure
            (status = Unix.WEXITED 0 && output = "9"
            && String.starts_with ~prefix:"warning[W2001]: --development defers 1 unproved" errors)
            "development/runtime retained actual failure behavior")
        [ [ "--development" ] ]);
  with_file ".l" (fun path ->
      with_file "" (fun executable ->
          write path
            "fun fail[e:Fail[Nat]]() effects {e} on e.fail(error) ensures false do perform e.fail(3) \
             end fun main() => (r:Nat) do return handle e:Fail[Nat] in fail[e]() with return \
             x=>7 fail(error)=>9 end end";
          let status, _, errors =
            execute "../bin/main.exe"
              [
                "build";
                path;
                "--development";
                "--sanitize";
                "--runtime";
                "../runtime/l_runtime.h";
                "-o";
                executable;
              ]
          in
          ensure
            (status = Unix.WEXITED 0
            && String.starts_with ~prefix:"warning[W2001]: --development defers 1 unproved" errors)
            "development native failure contract policy";
          let status, output, errors = execute executable [] in
          ensure
            (status = Unix.WEXITED 0 && output = "9" && errors = "")
            "development native did not execute actual failure path"));
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "library.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Errors signature fun fail[e:Fail[Nat]](value:Nat) => (r:Nat) effects {e} \
             on e.fail(error) ensures error==value end fun fail[errors:Fail[Nat]](input:Nat) => \
             (result:Nat) effects {errors} on errors.fail(message) ensures message==input do return \
             perform errors.fail(input) end";
          write application
            "import \"library.l\" as E fun main() => (r:Nat) ensures r==19 do return handle \
             errors:Fail[Nat] in E::fail[errors](19) with return value=>19 fail(message)=>message \
             end end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "failure-contract module alpha-renaming";
          let admitted = Prove.admit program in
          ensure (matches (Ok "19") (interpreted admitted)) "failure-contract module interpreter";
          ensure (matches (Ok "19") (native admitted)) "failure-contract module native";
          write library
            "module Errors signature fun fail[e:Fail[Nat]](value:Nat) => (r:Nat) effects {e} \
             on e.fail(input) ensures input==value end fun fail[errors:Fail[Nat]](input:Nat) => \
             (result:Nat) effects {errors} on errors.fail(message) ensures message==input do return \
             perform errors.fail(input) end";
          let collision = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure
            (Prove.success (Prove.run collision))
            "renaming captured the signature failure binder";
          write library
            "module Errors signature fun fail[e:Fail[Nat]](value:Nat) => (r:Nat) effects {e} \
             on e.fail(input) ensures input==value end fun fail[errors:Fail[Nat]](input:Nat) => \
             (result:Nat) effects {errors} do return perform errors.fail(input) end";
          let inherited = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run inherited)) "inherited failure interface";
          write library
            "module Errors signature fun sized[e:Fail[Array[Nat,n]],n:Nat](values:Array[Nat,n]) => (r:Nat) \
             effects {e} on e.fail(error) ensures size(error)==n end fun \
             sized[errors:Fail[Array[Nat,m]],m:Nat](input:Array[Nat,m]) => (result:Nat) effects {errors} \
             on errors.fail(message) ensures size(message)==m do return perform errors.fail(input) \
             end";
          write application
            "import \"library.l\" as E fun main() => (r:Nat) ensures r==3 do return handle \
             errors:Fail[Array[Nat,3]] in E::sized[errors]([2,7,11]) with return x=>3 \
             fail(message)=>size(message) end end";
          let dimensions = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure
            (Prove.success (Prove.run dimensions))
            "failure payload dimension interface renaming";
          let dimensions = Prove.admit dimensions in
          ensure
            (matches (Ok "3") (interpreted dimensions))
            "failure payload dimensions interpreter";
          ensure (matches (Ok "3") (native dimensions)) "failure payload dimensions native";
          write application "import \"library.l\" as E fun main() => (r:Nat) do return 0 end";
          List.iter
            (fun library_source ->
              write library library_source;
              try
                let program = L_language.Modules.load ~file:application |> Elaborate.check in
                ensure (not (Prove.success (Prove.run program))) "accepted false failure refinement"
              with Diagnostic.Error _ -> incr checks)
            [
              "module Errors signature fun fail[e:Fail[Nat]](value:Nat) => (r:Nat) effects {e} \
               on e.fail(error) ensures error==value end fun fail[e:Fail[Nat]](value:Nat) => \
               (r:Nat) effects {e} on e.fail(error) ensures error>value do return perform \
               e.fail(value) end";
              "module Errors type Secret=Hidden signature fun fail[e:Fail[Secret]]() effects {e} \
               on e.fail(error) ensures true end fun fail[e:Fail[Secret]]() effects {e} do end";
            ]));
  Printf.printf "%d failure-contract, handler, state, domain, module, and native checks passed\n"
    !checks
