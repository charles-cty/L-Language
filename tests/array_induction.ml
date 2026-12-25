open L_language
open Harness

let fold_observers =
  {|
fun integerTotal[n:Nat](xs:Array[Integer,n]) => (r:Integer) effects {} do
    return foldl(fun(acc:Integer,item:Integer)=>acc+item,toInteger(0),xs)
end

|}

let natural_fold =
  {|
fun naturalTotal[n:Nat](xs:Array[Nat,n]) => (r:Nat) effects {} do
    return foldl(fun(acc:Nat,item:Nat)=>acc+item,0,xs)
end
|}

let checked source =
  parse_and_check ~file:"array-induction.l" (fold_observers ^ natural_fold ^ source)

let good =
  [
    "theorem excluded[n:Nat](xs:Array[Integer,n]):n==0 implies integerTotal(xs)==0 proof assume \
     n==0 induct xs do case empty do show integerTotal(xs)==0 by arithmetic end case append do end \
     end end";
    "fun dynamic(xs:Bytes) do have naturalTotal(xs)>=0 proof induct xs do case empty do show \
     naturalTotal(xs)>=0 by arithmetic end case append do have \
     naturalTotal(take(size(xs)-1,xs))>=0 by induction show naturalTotal(xs)>=0 by induction end \
     end end end";
    "theorem length[n:Nat](xs:Array[Nat,n]):size(xs)==n proof induct xs do case empty do show \
     size(xs)==n by arithmetic end case append do show size(xs)==n by arithmetic end end end";
    "theorem natural[n:Nat](xs:Array[Nat,n]):naturalTotal(xs)>=0 proof induct xs do case empty do \
     show naturalTotal(xs)>=0 by arithmetic end case append do show naturalTotal(xs)>=0 by \
     induction end end end";
    "theorem signed[n:Nat](xs:Array[Integer,n]):(forall value in xs. value>=1) implies \
     integerTotal(xs)>=toInteger(n) proof assume forall value in xs. value>=1 induct xs do case \
     empty do show integerTotal(xs)>=toInteger(n) by arithmetic end case append do have \
     integerTotal(take(n-1,xs))>=toInteger(n-1) by induction have xs[n-1]>=1 by arithmetic show \
     integerTotal(xs)>=toInteger(n) by induction end end end";
    "theorem upper[n:Nat](xs:Array[Integer,n]):(forall value in xs. value<=-2) implies \
     integerTotal(xs)<=-2*toInteger(n) proof assume forall value in xs. value<=-2 induct xs do \
     case empty do show integerTotal(xs)<=-2*toInteger(n) by arithmetic end case append do have \
     integerTotal(take(n-1,xs))<=-2*toInteger(n-1) by induction have xs[n-1]<=-2 by arithmetic \
     show integerTotal(xs)<=-2*toInteger(n) by induction end end end";
    "theorem dynamic(xs:Bytes):naturalTotal(xs)>=0 proof induct xs do case empty do show \
     naturalTotal(xs)>=0 by arithmetic end case append do have \
     naturalTotal(take(size(xs)-1,xs))>=0 by induction show naturalTotal(xs)>=0 by induction end \
     end end";
    "fun generic[A,n:Nat](xs:Array[A,n]) do have size(xs)==n proof induct xs do case empty do show \
     size(xs)==n by arithmetic end case append do show size(xs)==n by arithmetic end end end end";
    "theorem product[n:Nat](xs:Array[(Nat,Nat),n]):size(xs)==n proof induct xs do case empty do \
     show size(xs)==n by arithmetic end case append do show size(xs)==n by arithmetic end end end";
    "theorem nested[n:Nat,m:Nat](xs:Array[Nat,n],ys:Array[Nat,m]):size(xs)+size(ys)==n+m proof \
     induct xs do case empty do induct ys do case empty do show size(xs)+size(ys)==n+m by \
     arithmetic end case append do show size(xs)+size(ys)==n+m by arithmetic end end end case \
     append do show size(xs)+size(ys)==n+m by arithmetic end end end";
    "theorem branch[n:Nat](xs:Array[Integer,n]):(forall value in xs. value>=0) implies \
     integerTotal(xs)>=0 proof assume forall value in xs. value>=0 induct xs do case empty do show \
     integerTotal(xs)>=0 by arithmetic end case append do case xs[n-1]==0 do have \
     integerTotal(take(n-1,xs))>=0 by induction show integerTotal(xs)>=0 by induction else have \
     integerTotal(take(n-1,xs))>=0 by induction have xs[n-1]>=0 by arithmetic show \
     integerTotal(xs)>=0 by induction end end end end";
    "fun local[n:Nat](xs:Array[Integer,n]) requires forall value in xs. value>=1 ensures \
     integerTotal(xs)>=toInteger(n) do have integerTotal(xs)>=toInteger(n) proof induct xs do case \
     empty do show integerTotal(xs)>=toInteger(n) by arithmetic end case append do have \
     integerTotal(take(n-1,xs))>=toInteger(n-1) by induction show integerTotal(xs)>=toInteger(n) \
     by induction end end end end";
    "fun alias[n:Nat](xs:Array[Nat,n]) do let count=size(xs) have count==n proof induct xs do case \
     empty do show count==n by arithmetic end case append do show count==n by arithmetic end end \
     end end";
    "fun withResource[n:Nat](xs:Array[Nat,n],view:borrow mut MutSlice[Nat]) do have size(xs)==n proof \
     induct xs do case empty do have viewLength(view)==viewLength(view) by reflexivity show \
     size(xs)==n by arithmetic end case append do show size(xs)==n by arithmetic end end end end";
  ]

let bad =
  [
    "theorem nonempty[n:Nat](xs:Array[Integer,n]):n>0 implies integerTotal(xs)>0 proof assume n>0 \
     induct xs do case empty do end case append do have integerTotal(take(n-1,xs))>0 by induction \
     show integerTotal(xs)>0 by induction end end end";
    "theorem domain[n:Nat](xs:Array[Nat,n]):xs[0]==xs[0] proof induct xs do case empty do show \
     xs[0]==xs[0] by reflexivity end case append do show xs[0]==xs[0] by reflexivity end end end";
    "theorem localDomain[n:Nat](xs:Array[Nat,n]):true proof induct xs do case empty do show true \
     by reflexivity end case append do have xs[n]==xs[n] by reflexivity show true by reflexivity \
     end end end";
    "fun forgotten[n:Nat](xs:Array[Nat,n]) do have size(xs)==n proof induct xs do case empty do \
     show size(xs)==n by arithmetic end case append do show size(xs)==n by arithmetic end end end \
     have n==0 by arithmetic end";
    "theorem empty[n:Nat](xs:Array[Nat,n]):n>0 proof induct xs do case empty do show n>0 by \
     arithmetic end case append do show n>0 by arithmetic end end end";
    "theorem append[n:Nat](xs:Array[Nat,n]):n==0 proof induct xs do case empty do show n==0 by \
     arithmetic end case append do show n==0 by arithmetic end end end";
    "theorem wrong[n:Nat](xs:Array[Integer,n]):integerTotal(xs)>=toInteger(n) proof induct xs do \
     case empty do show integerTotal(xs)>=toInteger(n) by arithmetic end case append do have \
     integerTotal(take(n-1,xs))>=toInteger(n-1) by induction show integerTotal(xs)>=toInteger(n) \
     by induction end end end";
    "theorem tooStrong[n:Nat](xs:Array[Integer,n]):(forall value in xs. value>=1) implies \
     integerTotal(xs)>=2*toInteger(n) proof assume forall value in xs. value>=1 induct xs do case \
     empty do show integerTotal(xs)>=2*toInteger(n) by arithmetic end case append do have \
     integerTotal(take(n-1,xs))>=2*toInteger(n-1) by induction show \
     integerTotal(xs)>=2*toInteger(n) by induction end end end";
    "theorem unsafeHypothesis[n:Nat](xs:Array[Nat,n]):n>0 implies n==1 proof assume n>0 induct xs \
     do case empty do end case append do have size(take(n-1,xs))==1 by induction show n==1 by \
     arithmetic end end end";
    "theorem repeated[n:Nat](xs:Array[Nat,n]):size(xs)==n proof induct xs do case empty do show \
     size(xs)==n by arithmetic end case append do induct xs do case empty do end case append do \
     end end end end end";
    "theorem shared[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]):size(xs)==n proof induct xs do case \
     empty do show size(xs)==n by arithmetic end case append do show size(xs)==n by arithmetic end \
     end end";
    "theorem fixed(xs:Array[Nat,3]):size(xs)==3 proof induct xs do case empty do show size(xs)==3 \
     by arithmetic end case append do show size(xs)==3 by arithmetic end end end";
    "theorem dependent[n:Nat](xs:Array[Array[Nat,n],n]):size(xs)==n proof induct xs do case empty \
     do show size(xs)==n by arithmetic end case append do show size(xs)==n by arithmetic end end \
     end";
    "theorem checked[n:Nat](xs:Array[I64,n]):sum(xs)==sum(xs) proof induct xs do case empty do \
     show sum(xs)==sum(xs) by arithmetic end case append do show sum(xs)==sum(xs) by reflexivity \
     end end end";
    "theorem failure[n:Nat](xs:Array[Nat,n]):size(xs)==n proof induct xs do case empty do have \
     false by arithmetic show size(xs)==n by arithmetic end case append do show size(xs)==n by \
     arithmetic end end end";
    "theorem branchLeak[n:Nat](xs:Array[Nat,n]):size(xs)==n proof induct xs do case empty do show \
     size(xs)==n by arithmetic end case append do have false by arithmetic show size(xs)==n by \
     arithmetic end end end";
    "fun local[n:Nat](xs:Array[Nat,n]) do let other:Array[Nat,n]=iota(n) have size(xs)==n proof \
     induct xs do case empty do show size(xs)==n by arithmetic end case append do show size(xs)==n \
     by arithmetic end end end end";
    "fun assertion[n:Nat](xs:Array[Nat,n]) do have n>0 proof induct xs do case empty do show n>0 \
     by arithmetic end case append do show n>0 by arithmetic end end end end";
  ]

let rejected =
  [
    "theorem scalar(n:Nat):true proof induct n do case empty do end case append do end end end";
    "theorem matrix[n:Nat,m:Nat](xs:Array[Nat,n,m]):true proof induct xs do case empty do end case \
     append do end end end";
    "theorem dimension[n:Nat](xs:Array[Nat,n]):true proof induct n do case empty do end case \
     append do end end end";
    "theorem wrong[n:Nat](xs:Array[Nat,n]):true proof induct xs do case zero do end case successor \
     do end end end";
    "theorem labels[n:Nat](xs:Array[Nat,n]):true proof induct xs do case empty do end case \
     successor do end end end";
    "fun shadow[n:Nat](xs:Array[Nat,n]) do let xs:Nat=0 have true proof induct xs do case empty do \
     end case append do end end end end";
  ]

let good_program source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (e : Prove.evidence) ->
        if not (Prove.proved e) then
          Printf.eprintf "%s: %s under %s\n%!" e.goal
            (Yojson.Basic.to_string (Prove.expression_json e.proposition))
            (Yojson.Basic.to_string (`List (List.map Prove.expression_json e.assumptions))))
      report.goals;
  ensure (Prove.success report) source;
  ignore (Prove.admit program);
  program

let () =
  let model =
    Syntax.parse ~file:"array-bound-model.l"
      (fold_observers
     ^ "theorem bound[n:Nat](xs:Array[Integer,n]):(forall value in xs. value>=minimumValue) \
        implies integerTotal(xs)>=perItemBound*toInteger(n) proof assume forall value in xs. \
        value>=minimumValue induct xs do case empty do show \
        integerTotal(xs)>=perItemBound*toInteger(n) by arithmetic end case append do have \
        integerTotal(take(n-1,xs))>=perItemBound*toInteger(n-1) by induction have \
        xs[n-1]>=minimumValue by arithmetic show integerTotal(xs)>=perItemBound*toInteger(n) by \
        induction end end end")
  in
  let theorem = List.hd model.theorems in
  for minimum = -2 to 2 do
    for bound = -2 to 2 do
      let rec expression (source : Syntax.expr) =
        let node =
          match source.node with
          | Syntax.Name "minimumValue" -> Syntax.Number (Z.of_int minimum)
          | Syntax.Name "perItemBound" -> Syntax.Number (Z.of_int bound)
          | Syntax.Binary (op, a, b) -> Syntax.Binary (op, expression a, expression b)
          | Syntax.Unary (op, x) -> Syntax.Unary (op, expression x)
          | Syntax.Call (f, args) -> Syntax.Call (expression f, List.map expression args)
          | Syntax.Index (x, i) -> Syntax.Index (expression x, expression i)
          | Syntax.Quantify (q, n, d, p) -> Syntax.Quantify (q, n, expression d, expression p)
          | node -> node
        in
        { source with node }
      in
      let rec proof commands =
        List.map
          (function
            | Syntax.Assume claim -> Syntax.Assume (expression claim)
            | Syntax.Have (claim, r) -> Syntax.Have (expression claim, r)
            | Syntax.Show (claim, r) -> Syntax.Show (expression claim, r)
            | Syntax.Induct (names, Branches (kind, base, step), at) ->
                Syntax.Induct (names, Branches (kind, proof base, proof step), at)
            | _ -> assert false)
          commands
      in
      let instance =
        { theorem with proposition = expression theorem.proposition; proof = proof theorem.proof }
      in
      let automatic =
        List.map
          (function
            | Syntax.Induct (names, _, at) -> Syntax.Induct (names, Automatic, at)
            | command -> command)
          instance.proof
      in
      (* A one-element vector at the minimum is a counterexample when minimum < bound.
         Adding elements preserves the bound exactly when minimum >= bound. *)
      List.iter
        (fun proof ->
          let program = Elaborate.check { model with theorems = [ { instance with proof } ] } in
          ensure
            (Prove.success (Prove.run program) = (minimum >= bound))
            "array induction differs from independent scalar lower-bound model")
        [ instance.proof; automatic ]
    done
  done;
  with_file ".l" (fun source ->
      write source
        "fun impossible[n:Nat](xs:Array[Nat,n]) do have false proof induct xs do case empty do \
         show false by arithmetic end case append do show false by arithmetic end end end end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                ("array induction admission: " ^ errors))
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  List.iter (fun source -> ignore (good_program source)) good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source;
      if Core.proofs program <> [] then
        ensure
          (rejects (fun () -> Prove.admit program))
          ("unproved array induction admitted: " ^ source))
    bad;
  List.iter
    (fun source ->
      ensure
        (rejects (fun () -> Elaborate.parse_and_check ~file:"rejected-array-induction.l" source))
        source)
    rejected;
  let program = Modules.load ~file:"../examples/array_induction.l" |> Elaborate.check in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "array induction replay";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.rule = Some Proof_rule.Array_induction
         && List.mem "trusted vector induction" e.dependencies)
       report.goals)
    "array induction evidence";
  let admitted = Prove.admit program in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "3"
    | _ -> false)
    "array induction interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure (status = Unix.WEXITED 0 && result = "3" && errors = "") "array induction native");
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-36" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "pre-array-induction report replayed";
  let model =
    good_program
      "fun checkedSum[n:Nat](xs:Array[Integer,n]) => (r:Integer) requires forall value in xs. \
       value>=1 ensures r>=toInteger(n) do have integerTotal(xs)>=toInteger(n) proof induct xs do \
       case empty do show integerTotal(xs)>=toInteger(n) by arithmetic end case append do have \
       integerTotal(take(n-1,xs))>=toInteger(n-1) by induction have xs[n-1]>=1 by arithmetic show \
       integerTotal(xs)>=toInteger(n) by induction end end end return integerTotal(xs) end"
    |> Prove.admit
  in
  let rec vectors length =
    if length = 0 then [ [] ]
    else
      List.concat_map
        (fun tail -> List.map (fun value -> value :: tail) [ -2; 0; 1; 3 ])
        (vectors (length - 1))
  in
  for length = 0 to 4 do
    List.iter
      (fun values ->
        let expected = List.fold_left ( + ) 0 values in
        let valid = List.for_all (fun value -> value >= 1) values in
        let vector =
          Interpret.Vector
            (Array.of_list
               (List.map (fun value -> Interpret.Num (Syntax.Integer, Z.of_int value)) values))
        in
        ensure
          (match Interpret.run model ~entry:"checkedSum" [ vector ] with
          | Ok (Interpret.Num (_, actual)) ->
              valid && Z.equal actual (Z.of_int expected) && expected >= length
          | Error _ -> not valid
          | _ -> false)
          "independent exact-sum and element-premise model")
      (vectors length)
  done;
  for length = 0 to 25 do
    let input =
      Interpret.Vector
        (Array.init length (fun i -> Interpret.Num (Syntax.Nat, Z.of_int ((i * 3) + 1))))
    in
    ensure
      (match Interpret.run admitted ~entry:"countBound" [ input ] with
      | Ok (Interpret.Num (_, actual)) -> Z.equal actual (Z.of_int length)
      | _ -> false)
      "independent vector-length model"
  done;
  with_file ".l" (fun source ->
      write source
        "fun naturalLower[n:Nat](input:Array[Nat,n]) => (result:Nat) requires forall value in \
         input. value>=1 ensures result>=n do have naturalTotal(input)>=n proof induct input do \
         case empty do show naturalTotal(input)>=n by arithmetic end case append do have \
         naturalTotal(take(n-1,input))>=n-1 by induction have input[n-1]>=1 by arithmetic show \
         naturalTotal(input)>=n by induction end end end return naturalTotal(input) end fun main() \
         => (r:Nat)do return naturalLower([1,3,7])end";
      let executable = parse_and_check (natural_fold ^ read source) |> proved in
      ensure
        (match Interpret.run executable ~entry:"main" [] with
        | Ok value -> Interpret.display value = "11"
        | _ -> false)
        "native Nat sum-bound interpreter";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true executable
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (status = Unix.WEXITED 0 && result = "11" && errors = "")
            "native Nat sum-bound execution"));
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
            "module Lemmas export theorem length[n:Nat](xs:Array[Nat,n]):size(xs)==n proof induct \
             xs do case empty do show size(xs)==n by arithmetic end case append do show \
             size(xs)==n by arithmetic end end end";
          write main
            "import \"lemmas.l\" as L fun count[n:Nat](xs:Array[Nat,n]) => (r:Nat) ensures r==n do \
             have size(xs)==n by L::length(xs) return size(xs) end fun main() => (r:Nat) do return \
             count([3,7,11]) end";
          let program = L_language.Modules.load ~file:main |> Elaborate.check in
          let report = Prove.run program in
          ensure (Prove.success report) "imported vector induction";
          let record = Prove.json program report in
          ensure (Prove.replay program record) "imported vector induction replay";
          ensure
            (List.exists
               (fun (e : Prove.evidence) ->
                 e.subject = "count"
                 && List.mem "trusted vector induction" e.dependencies
                 && List.mem "theorem:Lemmas::length" e.dependencies)
               report.goals)
            "vector induction dependencies lost through module theorem";
          write library
            "module Lemmas export theorem length[n:Nat](xs:Array[Nat,n]):size(xs)==n proof induct \
             xs do case empty do show size(xs)==n by arithmetic end case append do have false by \
             arithmetic show size(xs)==n by arithmetic end end end";
          let changed = L_language.Modules.load ~file:main |> Elaborate.check in
          ensure (not (Prove.replay changed record)) "changed vector induction replayed";
          ensure
            (rejects (fun () -> Prove.admit changed))
            "failed imported induction supplied erased evidence"));
  let plain =
    parse_and_check
      "fun countBound[n:Nat](input:Array[Nat,n]) => (result:Nat) ensures result==n do return \
       size(input) end fun main() => (result:Nat)do return countBound([3,7,11])end"
    |> Prove.admit
  in
  for steps = 1 to 30 do
    let outcome program =
      match Interpret.run ~limits:{ Interpret.steps; elements = 3 } program ~entry:"main" [] with
      | Ok value -> Ok (Interpret.display value)
      | Error failure -> Error failure.message
    in
    ensure (outcome admitted = outcome plain) "vector induction charged runtime proof resources"
  done;
  Printf.printf
    "%d vector-family induction, premise, type, domain, scope, replay, and native checks passed\n"
    !checks
