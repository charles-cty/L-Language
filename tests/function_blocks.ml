open L_language
open Harness

let checked source =
  parse_and_check ~file:"function-blocks.l"
    ({|
fun total(n:Nat) => (r:Nat) effects {} do
    return foldl(fun(acc:Nat,item:Nat)=>acc+item,0,iota(n))
end

rewrite theorem appendIndex(n:Nat): iota(n+1)==concat(iota(n),[n])
proof
    show iota(n+1)==concat(iota(n),[n]) by arithmetic
end

rewrite theorem step(n:Nat): total(n+1)==total(n)+n
proof
    have iota(n+1)==concat(iota(n),[n]) by appendIndex(n)
    show total(n+1)==total(n)+n by arithmetic
end

|}
   ^ source)

let good =
  [
    "fun use(n:Nat,xs:borrow mut MutSlice[Nat]) do have total(n)+3>=2*n proof induct n do case zero do \
     show total(n)+3>=2*n by arithmetic end case successor do have viewLength(xs)==viewLength(xs) \
     by reflexivity show total(n)+3>=2*n by induction end end end end";
    "fun use(b:borrow mut Buffer[Nat]) requires bufferLength(b)==0 and bufferCapacity(b)>=1 do assert \
     tryAppend(b,[7]) have bufferLength(b)==1 and old(bufferLength(b))==0 proof show \
     bufferLength(b)==1 and old(bufferLength(b))==0 by arithmetic end end";
    "fun use[n:Nat](xs:Array[Integer,n],k:Nat) requires forall i in iota(n). xs[i]>=0 requires \
     k<=n do have foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(k,xs))>=0 proof induct k \
     do case zero do show foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(k,xs))>=0 by \
     arithmetic end case successor do have \
     foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(k-1,xs))>=0 by induction have \
     xs[k-1]>=0 by arithmetic show foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(k,xs))>=0 \
     by induction end end end end";
    "fun use[n:Nat](xs:Array[Nat,n]) requires n>0 do have exists value in xs. value==xs[0] proof \
     witness xs[0] show xs[0]==xs[0] by reflexivity end end";
    "fun use(x:Nat) do have x>=0 proof show x>=0 by arithmetic end end";
    "fun use(x:Integer) do have x>=0 implies x+1>0 proof assume x>=0 show x+1>0 by arithmetic end \
     end";
    "fun use(x:Integer) do have max(x,0)>=0 proof case x>=0 do show max(x,0)>=0 by arithmetic else \
     show max(x,0)>=0 by arithmetic end end end";
    "fun use(x:Nat) do have x+x==2*x proof calc x+x == 2*x by arithmetic end end end";
    "fun use(x:Nat) do have x>=0 proof have x+1>0 proof show x+1>0 by arithmetic end show x>=0 by \
     arithmetic end end";
    "fun use(n:Nat,k:Nat) requires k<n do have exists i in iota(n). i==k proof witness k show k==k \
     by reflexivity end end";
    "fun use() do have exists i in iota(2). i==0 proof witness 0 show 0==0 by reflexivity end end";
    "fun use() do have exists i in [true,false]. i proof witness true show true by reflexivity end \
     end";
    "fun use() do have exists i in [toInteger(3)]. i==3 proof witness 3 show 3==3 by arithmetic \
     end end";
    "fun use() do have exists i in iota(2). exists j in [true]. j proof witness 1 witness true \
     show true by reflexivity end end";
    "fun use(flag:Bool) do have exists i in iota(2). i>=0 proof case flag do witness 0 show 0>=0 \
     by arithmetic else witness 1 show 1>=0 by arithmetic end end end";
    "theorem positive(x:Nat):x+1>0 proof show x+1>0 by arithmetic end fun use(x:Nat) do have x+1>0 \
     proof show x+1>0 by positive(x) end end";
    "theorem positive(x:Nat):x+1>0 proof show x+1>0 by arithmetic end fun use(x:Nat) do have x+1>0 \
     proof show x+1>0 by positive end end";
    "fun use(n:Nat) do let m=n+1 have m>n proof show m>n by arithmetic end end";
    "fun use() do var n:Nat=0 n:=2 have n==2 proof show n==2 by arithmetic end end";
    "fun use() do var n:Nat=0 while n<2 invariant n<=2 do have n<2 proof show n<2 by arithmetic \
     end n:=n+1 end end";
    "fun use(n:Nat) do have total(n)+3>=2*n proof induct n do case zero do show total(n)+3>=2*n by \
     arithmetic end case successor do show total(n)+3>=2*n by induction end end end end";
    "fun use(n:Nat) requires n<=7 do have total(n)+1>=n proof induct n do case zero do show \
     total(n)+1>=n by arithmetic end case successor do have total(n-1)+1>=n-1 by induction show \
     total(n)+1>=n by induction end end end end";
    "fun use(n:Nat) do let m=n have total(m)+3>=2*m proof induct n do case zero do show \
     total(m)+3>=2*m by arithmetic end case successor do show total(m)+3>=2*m by induction end end \
     end end";
    "fun use(b:borrow mut Buffer[Nat]) requires bufferLength(b)==0 do have \
     bufferLength(b)==old(bufferLength(b)) proof show bufferLength(b)==old(bufferLength(b)) by \
     arithmetic end end";
    "fun use() do buffer b:Nat capacity 1 do assert tryAppend(b,[7]) have bufferValues(b)[0]==7 \
     proof show bufferValues(b)[0]==7 by arithmetic end end end";
    "fun use(xs:borrow mut MutSlice[Nat]) do fill(xs,0) have forall i in iota(viewLength(xs)). \
     xs[i]==0 proof show forall i in iota(viewLength(xs)). xs[i]==0 by arithmetic end end";
    "theorem nested(x:Nat):x>=0 proof have x+1>0 proof show x+1>0 by arithmetic end show x>=0 by \
     arithmetic end";
    "theorem scoped(x:Integer):true proof have x>0 implies x>0 proof assume x>0 show x>0 by \
     arithmetic end show true by reflexivity end";
  ]

let unproved =
  [
    "fun use(n:Nat) do let xs:Array[Nat,n]=iota(n) have n>=0 proof induct n do case zero do show \
     n>=0 by arithmetic end case successor do show n>=0 by arithmetic end end end end";
    "fun use() do buffer b:Nat capacity 0 do have true proof case bufferValues(b)[0]==0 do show \
     true by reflexivity else show true by reflexivity end end end end";
    "fun use(b:borrow mut Buffer[Nat]) requires bufferLength(b)==0 and bufferCapacity(b)>=1 do assert \
     tryAppend(b,[7]) have old(bufferValues(b))[0]==old(bufferValues(b))[0] proof show \
     old(bufferValues(b))[0]==old(bufferValues(b))[0] by reflexivity end end";
    "theorem same(x:Nat):x==x proof show x==x by reflexivity end fun use() do buffer b:Nat \
     capacity 0 do have true proof show true by same(bufferValues(b)[0]) end end end";
    "fun use(b:borrow mut Buffer[Nat]) requires bufferLength(b)==0 and bufferCapacity(b)>=1 do assert \
     tryAppend(b,[7]) have bufferLength(b)==old(bufferLength(b)) proof show \
     bufferLength(b)==old(bufferLength(b)) by arithmetic end end";
    "fun use(n:Nat) do have n>=0 proof induct n do case zero do have false by arithmetic show n>=0 \
     by arithmetic end case successor do show n>=0 by arithmetic end end end end";
    "fun use() do have false proof show false by arithmetic end end";
    "fun use(x:Nat) do have x>0 proof show x>0 by arithmetic end end";
    "fun use(x:Nat) do have x>=0 proof have false by arithmetic show x>=0 by arithmetic end end";
    "fun use(x:Nat) do have x>=0 proof have false proof show false by arithmetic end show x>=0 by \
     arithmetic end end";
    "fun use(x:Nat) do have x>=0 proof show x+1>0 by arithmetic end end";
    "fun use(x:Nat) do have x>=0 proof assume false show x>=0 by arithmetic end end";
    "fun use(x:Integer) do have x>0 proof have x>0 implies x>0 proof assume x>0 show x>0 by \
     arithmetic end show x>0 by arithmetic end end";
    "fun use(b:Bool) do have b proof case b do show b by arithmetic else show b by arithmetic end \
     end end";
    "fun use(x:Nat) do have x>=0 proof case x==0 do show x>=0 by arithmetic else have false by \
     arithmetic show x>=0 by arithmetic end end end";
    "fun use(x:Nat) do have x+2==x proof calc x+2 == x+1 by arithmetic == x by arithmetic end end \
     end";
    "fun use(n:Nat) do have exists i in iota(n). i==n proof witness n show n==n by reflexivity end \
     end";
    "fun use() do have exists i in iota(0). i==0 proof witness 0 show 0==0 by reflexivity end end";
    "fun use() do have exists i in [3,7]. i==5 proof witness 5 show 5==5 by reflexivity end end";
    "fun use() do have exists i in iota(2). i==0 proof witness 1 show 1==0 by arithmetic end end";
    "fun use(x:I64) do have x+1>x proof show x+1>x by arithmetic end end";
    "fun use() do buffer b:Nat capacity 0 do have bufferValues(b)[0]==bufferValues(b)[0] proof \
     show bufferValues(b)[0]==bufferValues(b)[0] by reflexivity end end end";
    "fun use() do var n:Nat=0 have n==0 proof show n==0 by arithmetic end n:=1 have n==0 proof \
     show n==0 by arithmetic end end";
    "fun use() do var n:Nat=0 while n<1 invariant false do have false proof show false by \
     arithmetic end n:=1 end end";
    "fun use() do buffer b:Nat capacity 1 do have bufferLength(b)==0 proof show bufferLength(b)==0 \
     by arithmetic end assert tryAppend(b,[7]) have bufferLength(b)==0 proof show \
     bufferLength(b)==0 by arithmetic end end end";
    "fun use(n:Nat) do have total(n)+3>=2*n proof induct n do case zero do show total(n)+3>=2*n by \
     arithmetic end case successor do have false by arithmetic show total(n)+3>=2*n by induction \
     end end end end";
    "fun use(n:Nat) do have total(n)+3>=2*n proof induct n do case zero do show total(n)+3>=2*n by \
     arithmetic end case successor do induct n do case zero do end case successor do end end end \
     end end end";
    "theorem wrong(x:Nat):x>0 proof show x>0 by arithmetic end fun use(x:Nat) do have x>0 proof \
     show x>0 by wrong(x) end end";
    "theorem nested(x:Integer):x>0 proof have x>0 implies x>0 proof assume x>0 show x>0 by \
     arithmetic end show x>0 by arithmetic end";
  ]

let rejected =
  [
    "fun use() do have 7 proof end end";
    "fun use() do have true proof show true by absent end end";
    "fun use() do have true proof show true by arithmetic() end end";
    "fun use() do have exists i in iota(1). true proof witness true show true by reflexivity end \
     end";
    "fun use() do have true proof witness 0 end end";
    "fun use() do let n:Nat=0 have true proof induct n do case zero do end case successor do end \
     end end end";
    "fun use() do buffer b:Nat capacity 1 do have true proof have tryAppend(b,[1]) by arithmetic \
     show true by reflexivity end end end";
    "theorem same(x:Nat):x==x proof show x==x by reflexivity end fun use() do have true proof show \
     true by same(true) end end";
  ]

let check_program p source =
  let report = Prove.run p in
  if not (Prove.success report) then
    List.iter
      (fun (e : Prove.evidence) ->
        if not (Prove.proved e) then
          Printf.eprintf "%s: %s under %s\n%!" e.goal
            (Yojson.Basic.to_string (Prove.expression_json e.proposition))
            (Yojson.Basic.to_string (`List (List.map Prove.expression_json e.assumptions))))
      report.goals;
  ensure (Prove.success report) source;
  ignore (Prove.admit p);
  p

let good_program source = check_program (checked source) source

let () =
  let template =
    Syntax.parse ~file:"membership-model.l"
      "fun use(n:Nat,k:Nat) requires n==2 requires k==1 do have exists i in iota(n). i<n proof \
       witness k show k<n by arithmetic end end"
  in
  let fn = List.hd template.functions in
  let fixed name value =
    Syntax.expr fn.span
      (Syntax.Binary
         ( `Equal,
           Syntax.expr fn.span (Syntax.Name name),
           Syntax.expr fn.span (Syntax.Number (Z.of_int value)) ))
  in
  for n = 0 to 8 do
    for k = 0 to n + 1 do
      let program =
        Elaborate.check
          { template with functions = [ { fn with requires = [ fixed "n" n; fixed "k" k ] } ] }
      in
      ensure
        (Prove.success (Prove.run program) = (k < n))
        "proof membership differs from independent finite range model"
    done
  done;
  List.iter (fun source -> ignore (good_program source)) good;
  List.iter
    (fun source ->
      let p = checked source in
      ensure (not (Prove.success (Prove.run p))) source;
      if Core.proofs p <> [] then
        ensure (rejects (fun () -> Prove.admit p)) ("unproved block admitted: " ^ source))
    unproved;
  List.iter (fun source -> ensure (rejects (fun () -> checked source)) source) rejected;
  with_file ".l" (fun source ->
      write source
        "fun main() => (r:Nat) do have false proof show false by arithmetic end return 7 end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                ("unproved block CLI admission: " ^ errors))
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  let p =
    check_program
      (Modules.load ~file:"../examples/function_blocks.l" |> Elaborate.check)
      "function block example"
  in
  let report = Prove.run p in
  let record = Prove.json p report in
  ensure (Prove.replay p record) "block proof replay";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "prefixBound" && e.goal = "induction on n" && Prove.proved e)
       report.goals)
    "local induction evidence";
  let admitted = Prove.admit p in
  for n = 0 to 8 do
    for k = 0 to n + 1 do
      let result =
        Interpret.run admitted ~entry:"present"
          [ Interpret.Num (Syntax.Nat, Z.of_int n); Interpret.Num (Syntax.Nat, Z.of_int k) ]
      in
      ensure
        (match result with
        | Ok (Interpret.Num (_, actual)) -> k < n && Z.equal actual (Z.of_int k)
        | Error _ -> k >= n
        | _ -> false)
        "independent membership boundary model"
    done
  done;
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "(13,3)"
    | _ -> false)
    "block interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "(13,3)" && errors = "")
        ("block native: " ^ result ^ errors));
  for n = 0 to 40 do
    let sum = ref 0 in
    for i = 0 to n - 1 do
      sum := !sum + i
    done;
    ensure (!sum + 3 >= 2 * n) "independent prefix bound";
    ensure
      (match
         Interpret.run admitted ~entry:"prefixBound" [ Interpret.Num (Syntax.Nat, Z.of_int n) ]
       with
      | Ok (Interpret.Num (_, value)) -> Z.equal value (Z.of_int (!sum + 3))
      | _ -> false)
      "independent prefix result"
  done;
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "lemmas.l"
      and main = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter (fun path -> if Sys.file_exists path then Sys.remove path) [ library; main ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Lemmas export theorem nonnegative(n:Nat):n>=0 proof have n+1>0 proof show \
             n+1>0 by arithmetic end show n>=0 by arithmetic end";
          write main
            "import \"lemmas.l\" as L fun main() => (r:Nat) do let n:Nat=7 have n>=0 proof have \
             n+1>0 proof show n+1>0 by arithmetic end show n>=0 by L::nonnegative(n) end return n \
             end";
          let program = L_language.Modules.load ~file:main |> Elaborate.check in
          let report = Prove.run program in
          ensure (Prove.success report) "module nested proof";
          let record = Prove.json program report in
          ensure (Prove.replay program record) "module block replay";
          ensure
            (List.exists
               (fun (e : Prove.evidence) ->
                 e.subject = "main" && List.mem "theorem:Lemmas::nonnegative" e.dependencies)
               report.goals)
            "module block theorem dependency";
          write library
            "module Lemmas export theorem nonnegative(n:Nat):n>=0 proof have false proof show \
             false by arithmetic end show n>=0 by arithmetic end";
          let changed = L_language.Modules.load ~file:main |> Elaborate.check in
          ensure (not (Prove.replay changed record)) "changed nested proof replayed";
          ensure
            (rejects (fun () -> Prove.admit changed))
            "failed imported nested proof supplied evidence";
          write library
            "module Lemmas theorem nonnegative(n:Nat):n>=0 proof show n>=0 by arithmetic end";
          ensure
            (rejects (fun () -> L_language.Modules.load ~file:main))
            "private theorem resolved inside block"));
  let with_proof =
    good_program
      "fun main() => (r:Nat) do buffer b:Nat capacity 1 do have bufferValues(b)==bufferValues(b) \
       proof show bufferValues(b)==bufferValues(b) by reflexivity end have exists i in \
       iota(10000). i>=0 proof witness 9999 show 9999>=0 by arithmetic end assert tryAppend(b,[7]) \
       return bufferLength(b) end end"
    |> Prove.admit
  in
  let without_proof =
    checked
      "fun main() => (r:Nat) do buffer b:Nat capacity 1 do assert tryAppend(b,[7]) return \
       bufferLength(b) end end"
    |> Prove.admit
  in
  for steps = 1 to 40 do
    let outcome program =
      match Interpret.run ~limits:{ Interpret.steps; elements = 2 } program ~entry:"main" [] with
      | Ok value -> Ok (Interpret.display value)
      | Error failure -> Error failure.message
    in
    ensure (outcome with_proof = outcome without_proof) "proof block charged execution resources"
  done;
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true
        ~limits:{ Interpret.steps = 100; elements = 2 }
        with_proof ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "1" && errors = "")
        ("native proof block allocation: " ^ errors));
  Printf.printf
    "%d function proof block, scope, induction, witness, replay, and native checks passed\n" !checks
