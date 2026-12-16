open L_language
open Harness

let check ok message = if not ok then failwith message
let program source = Elaborate.parse_and_check ~file:"vcgen.l" source

let verify source =
  let p = program source in
  let report = Prove.run p in
  check (Prove.success report) source;
  check (Prove.replay p (Prove.json p report)) "VC replay";
  report

(* Each branch produces a different state. A suffix copied once per path
   generates 65,536 postconditions. A join needs just one. *)
let diamond statement =
  let count = 16 in
  let parameters = List.init count (fun i -> Printf.sprintf "b%d:Bool" i) |> String.concat "," in
  let body =
    List.init count (fun i ->
        if statement then Printf.sprintf "if b%d then x:=x+1 else x:=x end" i
        else Printf.sprintf "x:=if b%d then x+1 else x end" i)
    |> String.concat "\n"
  in
  let report =
    verify
      (Printf.sprintf "fun f(%s) => (r:Nat) effects {} ensures r<=%d do var x:Nat=0 %s return x end"
         parameters count body)
  in
  let posts = List.filter (fun e -> Prove.goal_kind e = "postcondition") report.goals in
  check (List.length report.requests <= 1) "independent inputs triggered path queries";
  check (List.length posts = 1 && List.length report.goals <= 2 * count) "duplicated branch suffix"

let () =
  List.iter diamond [ true; false ];
  let merged =
    verify
      {|
fun select(b:Bool,x:Nat,y:Nat) => (result:Nat)
    effects {} ensures result==(if b then x else y end)
do
    var a:Array[Nat,2]=[0,0]
    if b then a:=[x,3] else a:=[y,3] end
    return a[0]
end
fun pick[n:Nat](b:Bool,x:Array[Nat,n],y:Array[Nat,n],i:Nat) => (r:Nat)
    effects {} requires i<n
    ensures r==(if b then x[i] else y[i] end)
do
    let a=if b then x else y end
    return a[i]
end
fun choosePair(p:Bool,a:Nat,b:Nat) => (r:Nat)
    effects {} ensures r==a+b
do
    let pair=if p then (a,b) else (b,a) end
    return pair.0+pair.1
end
fun buf(b:Bool) => (r:Nat)
    effects {} ensures r==(if b then 5 else 6 end)
do
    buffer xs:Nat capacity 1 do
        if b then assert tryAppend(xs,[5]) else assert tryAppend(xs,[6]) end
        return bufferValues(xs)[0]
    end
end
|}
  in
  List.iter
    (fun name ->
      let posts =
        List.filter
          (fun (e : Prove.evidence) ->
            e.subject = name
            && Prove.goal_kind e = "postcondition"
            && match e.origin with Some { domain = false; _ } -> true | _ -> false)
          merged.goals
      in
      check (List.length posts = 1) ("split aggregate continuation " ^ name))
    [ "select"; "pick"; "choosePair"; "buf" ];
  let induction =
    verify
      {|
fun count(n:Nat) => (r:Nat) effects {} ensures r==n
do if n==0 then return 0 else return 1+count(n-1) end end
fun lex(n:Nat,m:Nat) => (r:Nat) effects {} ensures r==0
do if m>0 then return lex(n,m-1) else if n>0 then return lex(n-1,3) else return 0 end end end
|}
  in
  check
    (List.exists
       (fun (e : Prove.evidence) -> List.mem "well-founded induction:count" e.dependencies)
       induction.goals)
    "missing recursive contract dependency";
  let reject source =
    check
      (rejects (fun () -> Prove.admit (program source)))
      "a dependent obligation passed admission without its required proof"
  in
  let guarded =
    "fun inc(x:Nat) => (r:Nat) effects {} requires x>0 ensures r==x+1 do return x+1 end "
  in
  reject
    (guarded
   ^ {|
fun multi(x:Nat) => (r:Nat) effects {} do
    let f=fun(i:Nat)=>inc(i)
    let good=f(1)
    return f(x)
end
|}
    );
  reject
    (guarded
   ^ {|
fun escape() => (r:fn(Nat)->Nat) do
    let f=fun(i:Nat)=>inc(i)
    let good=f(1)
    return f
end
|}
    );
  reject
    {|
fun fake(n:Nat) => (r:Nat) effects {} ensures false
do if n==0 then return 0 else let z=fake(n-1) have false by auto return z end end
|};
  reject
    {|
fun pred(i:Nat,n:Nat) => (r:Bool) effects {} requires i+1<n ensures r do return true end
fun bad(n:Nat) effects {} requires n>2 do assert forall i in iota(n). pred(i,n) end
|};
  ignore
    (verify
       {|
fun positive(i:Nat,n:Nat) => (v:Bool)
    effects {} requires i<n
    ensures v
do return i<n end
fun allOk(n:Nat) => (r:Bool) effects {} ensures r
do return forall i in iota(n). positive(i,n) end
fun big() => (r:Bool) effects {} ensures r
do return forall i in iota(10000). positive(i,10000) end
fun stop(n:Nat) => (r:Bool) effects {} ensures r
do return handle e:Fail[Nat] in (forall i in iota(n). if i==0 then perform e.fail(i) else 1/0==0 end) with return b=>b fail(code)=>code==0 end end
fun successor(n:Nat) => (r:Nat) effects {} requires n>0 ensures r==n+1 do return n+1 end
fun call(x:Nat) => (r:Nat) effects {} ensures r==x+2
do return (fun(n:Nat)=>successor(n))(x+1) end
fun twice(x:Nat) => (r:Nat) effects {} ensures r==x+3
do
    let f=fun(n:Nat)=>successor(n)
    return f(f(x+1))
end
|});
  ignore
    (verify
       {|
fun choose(p:Bool,x:Nat) => (r:Nat)
    effects {} ensures (p implies r==x+1) and ((not p) implies r==x)
do
    var y:Nat=x
    if p then y:=y+1 else y:=x end
    return y
end
fun guard(p:Bool) => (r:Nat)
    effects {} ensures r==1
do
    if p then return 1 else assert not p end
    return 1
end
fun aborting(p:Bool) => (r:I64)
    effects {} ensures r==(if p then 7 else 4 end)
do
    return handle e:Fail[I64] in max(if p then perform e.fail(7) else 4 end,2)
           with return value=>value fail(code)=>code end
end
fun variant(n:Nat) effects {} do
    var i:Nat=0
    while i<n invariant i<=n decreases n-i do i:=i+1 end
end
fun short(p:Bool) => (r:Bool)
    effects {} requires not p
    ensures not r
do return p and (1/0==0) end
fun inc(x:Nat) => (r:Nat) effects {} requires x>0 ensures r==x+1 do return x+1 end
fun call(p:Bool,x:Nat) => (r:Nat)
    effects {} requires p implies x>0
    ensures r>0
do return if p then inc(x) else 1 end end
fun below(i:Nat) => (v:Bool)
    effects {} requires i<2
    ensures v iff i==0
do return i==0 end
fun shortForall() => (r:Bool) effects {} ensures not r
do return forall i in iota(3). below(i) end
fun shortExists() => (r:Bool) effects {} ensures r
do return exists i in iota(3). below(i) end
fun abortPrefix() => (r:Bool) effects {} ensures r
do
    return handle e:Fail[Nat] in
        (forall i in iota(3). if i==0 then perform e.fail(i) else true end)
        with return b=>b fail(code)=>code==0 end
end
fun reads(x:Nat) => (r:Nat) effects {} ensures r==2*x+1 do
    var m:Nat=x
    let before=m
    m:=m+1
    return before+m
end
|});
  List.iter
    (fun source -> check (not (Prove.success (Prove.run (program source)))) source)
    [
      "fun bad(p:Bool) => (r:Nat) ensures r==1 do var x:Nat=0 if p then x:=1 else x:=2 end \
       return x end";
      "fun early(p:Bool) => (r:Nat) ensures r==1 do if p then return 0 else assert not p end \
       return 1 end";
      "fun predicate(i:Nat) => (r:Bool) effects {} requires i<2 ensures r do return true end \
       fun bad() => (r:Bool) effects {} do return forall i in iota(3). predicate(i) end";
      "fun bad(x:Nat) => (r:Nat) effects {} do let f=fun(n:Nat)=>n-1 return f(x) end";
      "fun spin(n:Nat) => (r:Nat) do return spin(n) end fun bad(x:Nat) => (r:Nat) effects {} do \
       let f=fun(n:Nat)=>spin(n) return f(x) end";
      "fun cycle(i:Nat) => (r:Nat) effects {} do return cycle(i) end";
      "fun cycle(i:Nat,j:Nat) => (r:Nat) effects {} do if i==0 then return cycle(1,0) else return \
       cycle(0,1) end end";
      "fun wrong(i:Nat) => (r:Nat) effects {} ensures r==0 do if i==0 then return 1 else return \
       wrong(i-1) end end";
      "fun bad(p:Bool,x:Nat,y:Nat) => (r:Nat) effects {} ensures r==x do let z=if p then [x] else \
       [y] end return z[0] end";
      "fun leak(p:Bool) do if p then assert p else assert not p end assert p end";
      "fun bad(p:Bool) => (r:Bool) effects {} do return p and (1/0==0) end";
      "fun bad(p:Bool) => (r:I64) effects {} do return if p then 9223372036854775807+1 else 0 end end";
      "fun bad(n:Nat) effects {} do var i:Nat=0 while i<n invariant i<=n decreases n-i do i:=i end end";
      "fun bad() effects {} do var i:Nat=0 while i<1 invariant i<=1 decreases 1-i+1/0 do i:=i+1 end end";
      "fun bad() effects {} do var i:Nat=0 while i<1 invariant i==0 decreases 1-i do i:=i+1 end end";
      "fun bad() effects {} do while true do assert true end end";
      "fun bad[e:Fail[Nat]](p:Bool) effects {e} on e.fail(code) ensures code==0 do if p then perform \
       e.fail(1) else assert not p end end";
    ];
  ignore (verify "fun partial() do while true do assert true end end");
  let p = L_language.Modules.load ~file:"../examples/math_models.l" |> Elaborate.check in
  let report = Prove.run p in
  check (Prove.success report) "model client";
  List.iter
    (fun module_name ->
      check
        (List.exists
           (fun (e : Prove.evidence) ->
             String.starts_with ~prefix:(module_name ^ "::") e.subject
             && Prove.goal_kind e = "postcondition")
           report.goals)
        ("unchecked model " ^ module_name))
    [ "Sequence"; "Set"; "Map"; "Multiset" ];
  let p = Prove.admit p in
  (match Interpret.run p ~entry:"main" [] with
  | Ok value -> check (Interpret.display value = "3") "model result"
  | Error error -> failwith error.message);
  let executable = Temp.file "l-math-" ".exe" in
  Fun.protect
    ~finally:(fun () -> Sys.remove executable)
    (fun () ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true p
        ~entry:"main";
      let child = Unix.open_process_args_in executable [| executable |] in
      let answer = In_channel.input_all child in
      check
        (Unix.close_process_in child = Unix.WEXITED 0 && String.trim answer = "3")
        "native models");
  print_endline "WP, WLP, guarded joins, model contracts and both execution backends passed"
