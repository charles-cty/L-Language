open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked text = Elaborate.parse_and_check ~file:"failure-contracts.l" text

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path text =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

let with_file suffix action =
  let path = Temp.file "l-failure-contracts-" suffix in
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

let interpreted program =
  match Interpret.run program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let native program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true program
        ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, value, "" -> Ok value
      | Unix.WEXITED 2, "", error -> Error error
      | _, out, err -> failwith ("native failure-contracts: " ^ out ^ err))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let good =
  [
    "fn dimension[errors:Fail[Nat[2]],n:Nat](xs:Nat[n]) effects {errors} fails error:Nat[2] \
     ensures error==[n,n] do perform errors.fail([n,n]) end";
    "fn partial[e:Fail[Nat]](n:Nat) effects {e} fails error:Nat ensures true do perform \
     e.fail(n/0) end";
    "fn nested[e:Fail[Nat]](n:Nat) effects {e} fails error:Nat ensures error==n do perform \
     e.fail(perform e.fail(n)) end";
    "fn forwarded[e:Fail[Nat]](b:borrow Buffer[Nat],value:Nat) effects {e} requires \
     bufferLength(b)<bufferCapacity(b) fails error:Nat ensures \
     bufferValues(b)==concat(old(bufferValues(b)),[value]) do assert tryAppend(b,[value]) perform \
     e.fail(value) end fn caller[e:Fail[Nat]](b:borrow Buffer[Nat],value:Nat) effects {e} requires \
     bufferLength(b)<bufferCapacity(b) fails error:Nat ensures \
     bufferValues(b)==concat(old(bufferValues(b)),[value]) do forwarded[e](b,value) end";
    "fn generic[A,e:Fail[A]](value:A) returns (r:A) effects {e} fails error:A ensures true do \
     return perform e.fail(value) end";
    "fn never[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} ensures r==n fails error:Nat ensures \
     false do return n end";
    "total fn fail[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} ensures false fails error:Nat \
     ensures error==n do return perform e.fail(n) end";
    "fn branch[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} ensures r==n fails error:Nat \
     ensures n==0 and error==9 do if n==0 then return perform e.fail(9) else return n end end";
    "fn scoped[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} fails error:Nat ensures error==n do \
     let error:Nat=n return perform e.fail(error) end";
    "fn entry[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} fails error:Nat ensures \
     error==old(n) do var value=n value:=n+1 return perform e.fail(n) end";
    "fn snap[e:Fail[Nat]](b:borrow Buffer[Nat],n:Nat) effects {e} requires \
     bufferLength(b)<bufferCapacity(b) fails error:Nat ensures error==n and \
     bufferValues(b)==concat(old(bufferValues(b)),[n]) do assert tryAppend(b,[n]) perform \
     e.fail(n) end";
    "fn put[e:Fail[Nat]](xs:borrow MutSlice[Nat],i:Nat,n:Nat) effects {e} requires \
     i<viewLength(xs) fails error:Nat ensures values(xs)==update(old(values(xs)),i,n) and error==n \
     do viewWrite(xs,i,n) perform e.fail(n) end";
    "fn payload[e:Fail[Bytes]](n:Nat) effects {e} fails error:Bytes ensures size(error)==n do \
     perform e.fail(iota(n)) end";
    "fn two[a:Fail[Nat],b:Fail[String]](n:Nat) effects {a,b} fails code:Nat ensures code==n fails \
     message:String ensures message==\"zero\" and n==0 do if n==0 then perform b.fail(\"zero\") \
     else perform a.fail(n) end end";
    "fn same[a:Fail[Nat],b:Fail[Nat]](n:Nat) effects {a,b} fails code:Nat ensures code==n do if \
     n==0 then perform a.fail(n) else perform b.fail(n) end end";
    "fn caught[e:Fail[Nat]]() returns (r:Nat) effects {e} ensures r==3 fails error:Nat ensures \
     false do return handle local:Fail[Nat] in perform local.fail(2) with return value=>value \
     fail(error)=>error+1 end end";
    "fn forwarded[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} fails error:Nat ensures error==n \
     do return handle local:Fail[Nat] in perform local.fail(n) with return value=>value \
     fail(error)=>perform e.fail(error) end end";
    "fn fail[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} fails error:Nat ensures error==n do \
     return perform e.fail(n) end fn forwarding[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} \
     fails message:Nat ensures message==n do return fail[e](n) end";
    "fn fail[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} fails error:Nat ensures error==n do \
     return perform e.fail(n) end fn main() returns (r:Nat) ensures r==13 do return handle \
     e:Fail[Nat] in fail[e](13) with return value=>13 fail(error)=>error end end";
    "fn read[c:Reader[Nat]]() returns (r:Nat) effects {c} do return perform c.get() end fn main() \
     returns (r:Nat) ensures r==7 do return handle c:Reader[Nat] in read[c]() with return value=>7 \
     get() resume k=>resume k(9) end end";
    "fn direct[e:Fail[Nat]](n:Nat) effects {e} fails error:Nat ensures error==n do if n>0 then \
     perform e.fail(n) else perform e.fail(0) end end";
  ]

let bad =
  [
    "fn read[c:Reader[Nat]]() returns (r:Nat) effects {c} do return perform c.get() end fn \
     indirect[e:Fail[Nat]]() returns (r:Nat) effects {e} fails error:Nat ensures false do return \
     handle c:Reader[Nat] in read[c]() with return value=>value get() resume k=>resume k(perform \
     e.fail(7)) end end";
    "fn indirect[e:Fail[Nat]]() returns (r:Nat) effects {e} fails error:Nat ensures false do \
     return handle c:Reader[Nat] in perform c.get() with return value=>value get() resume \
     k=>resume k(perform e.fail(7)) end end";
    "fn hidden[e:Fail[Nat]](n:Nat) effects {e} fails error:Nat ensures false do let \
     value:Result[Nat,Nat]=Ok(n) match value with Ok(x)=>perform e.fail(x) Err(x)=>0 end end";
    "fn main() returns (r:Nat) ensures r==7 do let value:Result[Nat,Nat]=Ok(3) return handle \
     e:Fail[Nat] in match value with Ok(x)=>perform e.fail(x) Err(x)=>0 end with return x=>7 \
     fail(x)=>9 end end";
    "fn falseClaim[e:Fail[Nat]](n:Nat) effects {e} fails error:Nat ensures false do perform \
     e.fail(n) end";
    "fn wrongPayload[e:Fail[Nat]](n:Nat) effects {e} fails error:Nat ensures error==n+1 do perform \
     e.fail(n) end";
    "fn scope[e:Fail[Nat]]() returns (r:Nat) effects {e} ensures r==1 fails error:Nat ensures true \
     do perform e.fail(3) return 0 end fn main() returns (r:Nat) ensures r==1 do return handle \
     e:Fail[Nat] in scope[e]() with return value=>value fail(error)=>0 end end";
    "fn unknown[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} fails error:Nat ensures error==n \
     do return perform e.fail(n+1) end fn main() returns (r:Nat) ensures r==3 do return handle \
     e:Fail[Nat] in unknown[e](3) with return value=>3 fail(error)=>error end end";
    "fn unknown[e:Fail[Nat]](n:Nat) returns (r:Nat) effects {e} do return perform e.fail(n) end fn \
     main() returns (r:Nat) ensures r==3 do return handle e:Fail[Nat] in unknown[e](3) with return \
     value=>3 fail(error)=>error end end";
    "fn bounds[e:Fail[Bytes]](values:Bytes) effects {e} fails error:Bytes ensures \
     error[0]==error[0] do perform e.fail(values) end";
    "fn oldBounds[e:Fail[Nat],n:Nat](values:Nat[n]) effects {e} fails error:Nat ensures \
     old(values[0])==old(values[0]) do perform e.fail(0) end";
    "fn stale[e:Fail[Nat]](b:borrow Buffer[Nat],n:Nat) effects {e} fails error:Nat ensures \
     bufferValues(b)==old(bufferValues(b)) do tryAppend(b,[n]) perform e.fail(n) end";
    "fn negative[e:Fail[Nat]](n:Nat) effects {e} fails error:Nat ensures n>0 do perform e.fail(n) \
     end";
    "fn uninspected[e:Fail[Nat]](n:Nat) effects {e} fails error:Nat ensures false do let \
     result:Result[Nat,Nat]=Ok(n) match result with Ok(value)=>perform e.fail(value) \
     Err(message)=>0 end end";
  ]

let rejected =
  [
    "fn oldError[e:Fail[Nat]]() effects {e} fails error:Nat ensures old(error)==error do end";
    "fn absent() fails error:Nat ensures true do end";
    "fn wrong[e:Fail[Nat]]() effects {e} fails error:String ensures true do end";
    "fn shadow[e:Fail[Nat]](error:Nat) effects {e} fails error:Nat ensures true do end";
    "fn result[e:Fail[Nat]]() returns (r:Nat) effects {e} fails error:Nat ensures r==error do \
     return 0 end";
    "fn bad[e:Fail[Nat]]() effects {e} fails error:Nat ensures error do end";
    "fn duplicate[e:Fail[Nat]]() effects {e} fails a:Nat ensures true fails b:Nat ensures true do \
     end";
    "fn mutable[e:Fail[Nat]](b:borrow Buffer[Nat]) effects {e} fails error:Nat ensures \
     tryAppend(b,[1]) do end";
    "fn effect[e:Fail[Nat]]() effects {e} fails error:Nat ensures perform e.fail(0) do end";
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
      "fn fail[e:Fail[Nat]]() returns (r:Nat) effects {e} ensures false fails error:Nat ensures \
       error==7 do return perform e.fail(9) end fn main() returns (r:Nat) do let result:Nat=handle \
       errors:Fail[Nat] in fail[errors]() with return value=>7 fail(error)=>error end have \
       result==7 by arithmetic return result end"
  in
  ensure
    (try
       ignore (Prove.admit unproved);
       false
     with Diagnostic.Error _ -> true)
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
        (fun ((binder : Core.binding), condition) ->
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
        fn.failures)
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
      "fn appendFail[e:Fail[Nat]](b:borrow Buffer[Nat],value:Nat) effects {e} requires \
       bufferLength(b)<bufferCapacity(b) ensures false fails error:Nat ensures error==value and \
       bufferValues(b)==concat(old(bufferValues(b)),[value]) do assert tryAppend(b,[value]) \
       perform e.fail(value) end fn main() returns (r:Bytes) ensures r==[3,17] do buffer b:Nat \
       capacity 2 do assert tryAppend(b,[3]) return handle errors:Fail[Nat] in \
       appendFail[errors](b,17) with return x=>[] fail(error)=>bufferValues(b) end end end"
  in
  ensure (Prove.success (Prove.run state)) "exceptional buffer state propagates to handler";
  let state = Prove.admit state in
  ensure (matches (Ok "[3,17]") (interpreted state)) "exceptional buffer interpreter";
  ensure (matches (Ok "[3,17]") (native state)) "exceptional buffer native";
  let slices =
    checked
      "fn putFail[e:Fail[Nat]](xs:borrow MutSlice[Nat],value:Nat) effects {e} requires \
       viewLength(xs)>0 ensures false fails error:Nat ensures \
       values(xs)==update(old(values(xs)),0,value) and error==value do viewWrite(xs,0,value) \
       perform e.fail(value) end fn main() returns (r:Nat[4]) ensures r==[2,19,11,13] do var \
       xs:Nat[4]=[2,7,11,13] borrow splitMut(xs,1) as (left,right) do handle errors:Fail[Nat] in \
       putFail[errors](right,19) with return x=>0 fail(error)=>0 end end return xs end"
  in
  ensure (Prove.success (Prove.run slices)) "exceptional slice state and disjoint frame";
  let slices = Prove.admit slices in
  ensure (matches (Ok "[2,19,11,13]") (interpreted slices)) "exceptional slice interpreter";
  ensure (matches (Ok "[2,19,11,13]") (native slices)) "exceptional slice native";
  let failure_order =
    checked
      "fn main() returns (r:Nat) do return handle errors:Fail[Nat] in perform errors.fail(1/0) \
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
      "fn scenario(n:Nat) returns (r:Nat) do return handle outside:Fail[Nat] in (handle \
       inside:Fail[Nat] in if n<4 then perform outside.fail(n+11) else perform inside.fail(n+3) \
       end with return x=>x fail(error)=>error*2 end)+1 with return x=>x fail(error)=>error+100 \
       end end fn main() returns (r:Nat[8]) do return \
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
        "fn fail[e:Fail[Nat]]() effects {e} fails error:Nat ensures false do perform e.fail(3) end \
         fn main() returns (r:Nat) do return handle e:Fail[Nat] in fail[e]() with return x=>7 \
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
            "fn fail[e:Fail[Nat]]() effects {e} fails error:Nat ensures false do perform e.fail(3) \
             end fn main() returns (r:Nat) do return handle e:Fail[Nat] in fail[e]() with return \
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
            "module Errors signature fn fail[e:Fail[Nat]](value:Nat) returns (r:Nat) effects {e} \
             fails error:Nat ensures error==value end fn fail[errors:Fail[Nat]](input:Nat) returns \
             (result:Nat) effects {errors} fails message:Nat ensures message==input do return \
             perform errors.fail(input) end";
          write application
            "import \"library.l\" as E fn main() returns (r:Nat) ensures r==19 do return handle \
             errors:Fail[Nat] in E::fail[errors](19) with return value=>19 fail(message)=>message \
             end end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "failure-contract module alpha-renaming";
          let admitted = Prove.admit program in
          ensure (matches (Ok "19") (interpreted admitted)) "failure-contract module interpreter";
          ensure (matches (Ok "19") (native admitted)) "failure-contract module native";
          write library
            "module Errors signature fn fail[e:Fail[Nat]](value:Nat) returns (r:Nat) effects {e} \
             fails input:Nat ensures input==value end fn fail[errors:Fail[Nat]](input:Nat) returns \
             (result:Nat) effects {errors} fails message:Nat ensures message==input do return \
             perform errors.fail(input) end";
          let collision = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure
            (Prove.success (Prove.run collision))
            "renaming captured the signature failure binder";
          write library
            "module Errors signature fn fail[e:Fail[Nat]](value:Nat) returns (r:Nat) effects {e} \
             fails input:Nat ensures input==value end fn fail[errors:Fail[Nat]](input:Nat) returns \
             (result:Nat) effects {errors} do return perform errors.fail(input) end";
          let inherited = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run inherited)) "inherited failure interface";
          write library
            "module Errors signature fn sized[e:Fail[Nat[n]],n:Nat](values:Nat[n]) returns (r:Nat) \
             effects {e} fails error:Nat[n] ensures size(error)==n end fn \
             sized[errors:Fail[Nat[m]],m:Nat](input:Nat[m]) returns (result:Nat) effects {errors} \
             fails message:Nat[m] ensures size(message)==m do return perform errors.fail(input) \
             end";
          write application
            "import \"library.l\" as E fn main() returns (r:Nat) ensures r==3 do return handle \
             errors:Fail[Nat[3]] in E::sized[errors]([2,7,11]) with return x=>3 \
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
          write application "import \"library.l\" as E fn main() returns(r:Nat) do return 0 end";
          List.iter
            (fun library_source ->
              write library library_source;
              try
                let program = L_language.Modules.load ~file:application |> Elaborate.check in
                ensure (not (Prove.success (Prove.run program))) "accepted false failure refinement"
              with Diagnostic.Error _ -> incr checks)
            [
              "module Errors signature fn fail[e:Fail[Nat]](value:Nat) returns (r:Nat) effects {e} \
               fails error:Nat ensures error==value end fn fail[e:Fail[Nat]](value:Nat) returns \
               (r:Nat) effects {e} fails error:Nat ensures error>value do return perform \
               e.fail(value) end";
              "module Errors type Secret=Hidden signature fn fail[e:Fail[Secret]]() effects {e} \
               fails error:Secret ensures true end fn fail[e:Fail[Secret]]() effects {e} do end";
            ]));
  Printf.printf "%d failure-contract, handler, state, domain, module, and native checks passed\n"
    !checks
