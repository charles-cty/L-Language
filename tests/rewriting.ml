open L_language
open Harness

let check condition message = if not condition then failwith message
let program source = Elaborate.parse_and_check ~file:"rewriting.l" source
let proves source = Prove.success (Prove.run (program source))

let guarded =
  read "../examples/conditional_rewrite.l"
  ^ {|
fun branch(x:Integer,y:Integer,z:Integer,w:Integer)
    requires x<=y
    requires y<=z
    requires x>=0
    ensures (if z<=0 then (x*w)*w else 0 end)==0
do end
fun quantified[n:Nat](xs:Array[Integer,n],y:Integer,z:Integer,w:Integer)
    requires y<=z
    requires z<=0
    ensures forall i in iota(n). (xs[i]<=y and xs[i]>=0) implies (xs[i]*w)*w==0
do end
fun boundary(x:Integer,w:Integer)
    requires x==0
    ensures (x*w)*w==0
do end
|}

(* Nonlinear products keep the arithmetic solver from proving the test
   goals directly. Each successful proof must eliminate an operand. *)
let local_rules () =
  let p =
    program
      {|
    fun guarded(x:Integer,y:Integer,z:Integer,p:Bool,q:Bool)
        requires p
        requires q
        requires p implies q implies x*y==0
        ensures (x*y)*z==0
    do end
    fun derived(x:Integer,y:Integer,z:Integer,p:Bool)
        requires p
        requires x==0
        ensures (x*y)*z==0
    do
        have p implies x*y==0 by auto
    end
    fun exhaustive(x:Integer,y:Integer,z:Integer,p:Bool)
        requires p implies x*y==0
        requires (not p) implies x*y==0
        ensures (x*y)*z==0
    do end
    fun branches(x:Integer,y:Integer,p:Bool)
        ensures (if p then x else 0 end)*(if p then 0 else y end)==0
    do end
  |}
  in
  let report = Prove.run p in
  check (Prove.success report) "local implications and automatic branches";
  let json = Prove.json p report in
  check (Prove.replay p json) "automatic branch replay";
  let rec remove key = function
    | `List xs -> `List (List.map (remove key) xs)
    | `Assoc fields ->
        `Assoc (List.remove_assoc key fields |> List.map (fun (k, v) -> (k, remove key v)))
    | x -> x
  in
  List.iter
    (fun key -> check (not (Prove.replay p (remove key json))) ("replayed missing " ^ key))
    [ "premises"; "yes"; "no" ];
  List.iter
    (fun source -> check (not (proves source)) source)
    [
      {|fun missing(x:Integer,y:Integer,z:Integer,p:Bool,q:Bool)
            requires p
            requires p implies q implies x*y==0
            ensures (x*y)*z==0 do end|};
      {|fun rigid(x:Integer,y:Integer,z:Integer,p:Bool)
            requires p
            requires p implies x*y==0
            ensures z*y==0 do end|};
      {|fun cycle(x:Integer,y:Integer,z:Integer)
            requires x*y==0 implies x*z==0
            requires x*z==0 implies x*y==0
            ensures x*y==0 do end|};
      {|fun leak(x:Integer,y:Integer,p:Bool)
            ensures (if p then x else y end)*(if p then 0 else y end)==0 do end|};
      {|fun domain(x:Integer,p:Bool)
            ensures (if p then x/0 else 0 end)==0 do end|};
    ]

let comparison =
  {|
import "../stdlib/array_laws.l" as ArrayLaws

fun sums[n:Nat](x:Array[Integer,n])
    ensures sum(compress(x>=1,x))==sum(rank(max,(0,0))(0,x))
    ensures sum(compress(0<x,x))==sum(rank(max,(0,0))(x,0))
    ensures sum(compress(x>=0,x))==sum(compress(x>0,x))
    ensures sum(compress(x<0,x))==sum(rank(min,(0,0))(0,x))
    ensures sum(compress(0>=x,x))==sum(rank(min,(0,0))(x,0))
do
    have rank(select,(0,0,0))(x>=1,x,0)==rank(max,(0,0))(0,x) by arithmetic
    have rank(select,(0,0,0))(0<x,x,0)==rank(max,(0,0))(x,0) by arithmetic
    have rank(select,(0,0,0))(x>=0,x,0)==rank(max,(0,0))(0,x) by arithmetic
    have rank(select,(0,0,0))(x<0,x,0)==rank(min,(0,0))(0,x) by arithmetic
    have rank(select,(0,0,0))(0>=x,x,0)==rank(min,(0,0))(x,0) by arithmetic
    have sum(compress(x>=1,x))==sum(rank(max,(0,0))(0,x))
        by ArrayLaws::maskedTotal(x>=1,x,rank(max,(0,0))(0,x))
    have sum(compress(0<x,x))==sum(rank(max,(0,0))(x,0))
        by ArrayLaws::maskedTotal(0<x,x,rank(max,(0,0))(x,0))
    have sum(compress(x>=0,x))==sum(rank(max,(0,0))(0,x))
        by ArrayLaws::maskedTotal(x>=0,x,rank(max,(0,0))(0,x))
    have sum(compress(x>0,x))==sum(rank(max,(0,0))(0,x)) by ArrayLaws::positiveSum(x)
    have sum(compress(x<0,x))==sum(rank(min,(0,0))(0,x))
        by ArrayLaws::maskedTotal(x<0,x,rank(min,(0,0))(0,x))
    have sum(compress(0>=x,x))==sum(rank(min,(0,0))(x,0))
        by ArrayLaws::maskedTotal(0>=x,x,rank(min,(0,0))(x,0))
    have sum(compress(x>=0,x))==sum(compress(x>0,x)) by arithmetic
end

fun general[n:Nat](x:Array[Integer,n],y:Array[Integer,n],k:Integer)
    ensures sum(compress(k<x,y))==sum(rank(select,(0,0,0))(x>k,y,0))
    ensures size(compress(k+3<x,x))==size(compress(x>k+3,x))
    ensures compress(x<=y,x)==compress(y>=x,x)
    ensures all(compress(k<x,x)>k)
    ensures compress(map(fun(v:Integer)=>k<v,x),x)==compress(map(fun(v:Integer)=>v>k,x),x)
do
    have sum(compress(x>k,y))==sum(rank(select,(0,0,0))(x>k,y,0)) by ArrayLaws::maskedSum(x>k,y)
end

fun samePosition[n:Nat](xs:Array[Integer,n],ys:Array[Integer,n],mask:Array[Bool,n],i:Nat)
    requires forall k in iota(n). xs[k]<ys[k]
    requires i<size(compress(mask,xs))
    requires i<size(compress(mask,ys))
    ensures compress(mask,xs)[i]<compress(mask,ys)[i]
do end

fun grid[m:Nat,n:Nat](x:Array[Nat,m,n],y:Array[Nat,m,n])
    ensures transpose(x<y)==transpose(y>x)
do end

fun forward[n:Nat](x:Array[Integer,n],f:fn(Array[Bool,n]) -> Nat)
    => (r:Nat)
    ensures r==f(x>0)
do
    let p=x>=1
    have p==(x>0) by auto
    return f(x>=1)
end

fun backward[n:Nat](x:Array[Integer,n],f:fn(Array[Bool,n]) -> Nat)
    => (r:Nat)
    ensures r==f(x>0)
do
    let p=x>0
    have p==(x>=1) by auto
    return f(x>=1)
end

fun callback[n:Nat](x:Array[Integer,n],f:fn(Array[Bool,n]) -> Nat)
    => (r:Nat)
    ensures r==f(x>0)
do return f(0<x) end
|}

let controls =
  [
    {|fun differentMasks[n:Nat](xs:Array[Integer,n],ys:Array[Integer,n],a:Array[Bool,n],b:Array[Bool,n],i:Nat)
        requires forall k in iota(n). xs[k]<ys[k]
        requires i<size(compress(a,xs))
        requires i<size(compress(b,ys))
        ensures compress(a,xs)[i]<compress(b,ys)[i]
      do end|};
    "fun missing(x:Integer,y:Integer) ensures max(x,0)*y==0 do end";
    "fun opposite(x:Integer,y:Integer) requires x>0 ensures max(x,0)*y==0 do end";
    "fun leak(x:Integer,y:Integer) ensures (if x<=0 then toInteger(0) else max(x,0)*y end)==0 do \
     end";
    "fun domain(x:Integer,y:Integer) ensures max(x/0,0)*y==0 do end";
    "fun masks[n:Nat](x:Array[Integer,n]) ensures compress(x>=0,x)==compress(x>0,x) do end";
    "fun other[n:Nat](x:Array[Integer,n],y:Array[Integer,n]) ensures \
     sum(compress(x<0,y))==sum(rank(min,(0,0))(0,x)) do end";
    "fun strict[n:Nat](x:Array[Integer,n]) ensures all(compress(x>=0,x)>0) do end";
    "fun distinct[n:Nat](x:Array[Integer,n],f:fn(Array[Bool,n]) -> Nat,g:fn(Array[Bool,n]) -> Nat) \
     ensures f(x>0)==g(0<x) do end";
    "fun shape[n:Nat,m:Nat](x:Array[Integer,n],mask:Array[Bool,m]) ensures \
     sum(compress(mask,x))==sum(rank(select,(0,0,0))(mask,x,0)) do end";
  ]

let modules () =
  let directory = Filename.temp_dir ~temp_dir:(Temp.directory ()) "rewrite-" "" in
  let library = Filename.concat directory "rules.l" in
  let file = Filename.concat directory "client.l" in
  let load () =
    L_language.Modules.load_source ~file
      {|
      import "rules.l" as Rules
      fun client(x:Integer,y:Integer,z:Integer,w:Integer)
          requires x<=y
          requires y<=z
          requires z<=0
          requires x>=0
          ensures (x*w)*w==0
      do end
    |}
    |> Elaborate.check |> Prove.run |> Prove.success
  in
  Fun.protect
    ~finally:(fun () ->
      Sys.remove library;
      Unix.rmdir directory)
    (fun () ->
      Certificate.write library
        {|
        module Rules
        rewrite theorem cut(x:Integer,w:Integer): x==0 implies x*w==0
        proof assume x==0 show x*w==0 by auto end
      |};
      check (not (load ())) "private rule escaped";
      Certificate.write library
        {|
        module Rules
        export rewrite theorem cut(x:Integer,w:Integer): x==0 implies x*w==0
        proof assume x==0 show x*w==0 by auto end
      |};
      check (load ()) "exported rule unavailable";
      Certificate.write library
        {|
        module Rules : Empty
        signature Empty do end
        module Private do
          export rewrite theorem cut(x:Integer,w:Integer): x==0 implies x*w==0
          proof assume x==0 show x*w==0 by auto end
        end
      |};
      check (not (load ())) "private submodule rule escaped")

let replacement_theory () =
  let load text = Prove.checked_rewrites ~file:"untrusted.l" text in
  let invalid =
    load {|
    rewrite theorem invalid(x:Integer): x+1==0
    proof show x+1==0 by auto end
  |}
  in
  let open Logic_term in
  let args = [ V (123, Core.Scalar Syntax.Integer); N Z.one ] in
  check (invalid (`Minus, 2) (Op (`Minus, args)) = []) "unrelated proof forced";
  check
    (rejects (fun () -> invalid (`Plus, 2) (Op (`Plus, args))))
    "unproved replacement entered the theory";
  let derived =
    load
      {|
    theorem falseLemma(x:Integer): x+1==0
    proof show x+1==0 by auto end
    rewrite theorem derived(x:Integer): x+1==0
    proof show x+1==0 by falseLemma(x) end
  |}
  in
  check
    (rejects (fun () -> derived (`Plus, 2) (Op (`Plus, args))))
    "unproved dependency entered the theory";
  check
    (rejects (fun () -> (load "fun unchecked() ensures false do end") (`Plus, 2) (Op (`Plus, args))))
    "unchecked code in implicit import"

let () =
  replacement_theory ();
  local_rules ();
  let library = program (L_language.Modules.read "../stdlib/rewrite.l") in
  let report = Prove.run library in
  check (Prove.success report) "standard theorem cited itself";
  let obligations, _ = Prove.prove_theorems ~base:Prove.no_rules library in
  check (obligations <> [] && List.for_all Prove.proved obligations) "standard theory needs itself";
  let syntax = Syntax.parse ~file:"guarded.l" guarded in
  let ordinary =
    List.map (fun (t : Syntax.theorem) -> { t with rewrite = false }) syntax.theorems
  in
  let control = Prove.run (Elaborate.check { syntax with theorems = ordinary }) in
  check
    (List.exists
       (fun (e : Prove.evidence) -> e.subject = "client" && not (Prove.proved e))
       control.goals)
    "ordinary theorem used as a rule";
  let p = Elaborate.check syntax in
  let report = Prove.run p in
  check (Prove.success report) "guarded rule or branch scope";
  List.iter
    (fun subject ->
      check
        (List.exists
           (fun (e : Prove.evidence) ->
             e.subject = subject && List.mem "theorem:cut" e.dependencies)
           report.goals)
        ("lost dependency for " ^ subject))
    [ "client"; "quantified"; "branch" ];
  let json = Prove.json p report in
  check (Prove.replay p json) "rewrite replay";
  let rec tamper = function
    | `List xs -> `List (List.map tamper xs)
    | `Assoc fields ->
        `Assoc
          (List.map
             (function
               | "premises", `List (_ :: _) -> ("premises", `List []) | k, v -> (k, tamper v))
             fields)
    | x -> x
  in
  check (not (Prove.replay p (tamper json))) "removed premise replayed";
  List.iter
    (fun source ->
      let case = Syntax.parse ~file:"control.l" source in
      let negative = Elaborate.check { case with theorems = syntax.theorems } in
      check (not (Prove.success (Prove.run negative))) source)
    controls;
  let invalid =
    program
      {|
    rewrite theorem invalid(x:Integer): max(x,0)==0
    proof show max(x,0)==0 by auto end
    fun use(x:Integer,y:Integer) ensures max(x,0)*y==0 do end
  |}
  in
  check
    (List.exists
       (fun (e : Prove.evidence) -> e.subject = "use" && not (Prove.proved e))
       (Prove.run invalid).goals)
    "unverified theorem entered the theory";
  check
    (rejects (fun () ->
         proves
           {|
    rewrite theorem free(x:Integer,y:Integer): y==x implies max(x,x)==y
    proof assume y==x show max(x,x)==y by auto end
  |}))
    "unbound parameter accepted";
  let loops =
    program
      {|
    rewrite theorem sign(x:Integer): (0<x) iff (x>=1)
    proof show (0<x) iff (x>=1) by auto end
    rewrite theorem swap(x:Integer,y:Integer): max(x,y)==max(y,x)
    proof show max(x,y)==max(y,x) by auto end
    rewrite theorem expand(x:Integer): max(x,0)==max(max(x,0),0)
    proof show max(x,0)==max(max(x,0),0) by auto end
    fun wrong(x:Integer,y:Integer) ensures max(x,0)*y==0 do end
  |}
  in
  let failures =
    (Prove.run loops).goals
    |> List.filter_map (fun (e : Prove.evidence) -> if Prove.proved e then None else Some e.subject)
  in
  check (failures = [ "wrong" ]) "expansion and permutation guards";
  let repeated =
    program
      {|
    rewrite theorem cancel(x:Integer): (x-x)==0
    proof show (x-x)==0 by auto end
    fun same(x:Integer,y:Integer) ensures (x-x)*y==0 do end
    fun different(x:Integer,y:Integer) ensures (x-y)*y==0 do end
    fun partial(x:Integer,y:Integer) ensures (x/0-x/0)*y==0 do end
  |}
  in
  let report = Prove.run repeated in
  let failed subject =
    List.exists
      (fun (e : Prove.evidence) -> e.subject = subject && not (Prove.proved e))
      report.goals
  in
  check
    ((not (failed "same")) && failed "different" && failed "partial")
    "repeated variable or erased domain";
  let p = program comparison in
  let report = Prove.run p in
  List.iter
    (fun (goal : Prove.evidence) ->
      if not (Prove.proved goal) then Printf.eprintf "%s: %s\n%!" goal.subject goal.goal)
    report.goals;
  check (Prove.success report) "comparison, congruence or masked sum";
  modules ();
  print_endline "Conditional rewriting, scope, evidence, selection and congruence checks passed"
