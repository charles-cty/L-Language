open L_language
open Harness

let checked = parse_and_check ~file:"extrema.l"

let integer_laws =
  {|import "../stdlib/extrema_laws.l" as Extrema
    import "../stdlib/reduction_laws.l" as Reduction
    theorem minBound[n:Nat](xs:Array[Integer,n],i:Nat): i<n implies minimum(xs)<=xs[i]
    proof show i<n implies minimum(xs)<=xs[i] by Extrema::minimumBound(xs,i) end

    theorem maxBound[n:Nat](xs:Array[Integer,n],i:Nat): i<n implies maximum(xs)>=xs[i]
    proof show i<n implies maximum(xs)>=xs[i] by Reduction::maximumGeItem(xs,i) end

    theorem related[n:Nat](xs:Array[Integer,n]): n>0 implies minimum(xs)<=maximum(xs)
    proof show n>0 implies minimum(xs)<=maximum(xs) by Extrema::bounds(xs) end

    theorem lower[n:Nat](xs:Array[Integer,n],bound:Integer):
        n>0 implies ((forall v in xs. v>=bound) iff minimum(xs)>=bound)
    proof
        show n>0 implies ((forall v in xs. v>=bound) iff minimum(xs)>=bound)
            by Reduction::minimumLowerBound(xs,bound)
    end

    theorem upper[n:Nat](xs:Array[Integer,n],bound:Integer):
        n>0 implies ((forall v in xs. v<=bound) iff maximum(xs)<=bound)
    proof
        show n>0 implies ((forall v in xs. v<=bound) iff maximum(xs)<=bound)
            by Reduction::maximumUpperBound(xs,bound)
    end

    theorem some[n:Nat](xs:Array[Integer,n]):
        n>0 implies exists i in iota(n). xs[i]==minimum(xs)
    proof
        show n>0 implies exists i in iota(n). xs[i]==minimum(xs) by Extrema::minimumIndex(xs)
    end

    theorem existsMaximum[n:Nat](xs:Array[Integer,n]):
        n>0 implies exists value in xs. value==maximum(xs)
    proof
        show n>0 implies exists value in xs. value==maximum(xs) by Extrema::maximumItem(xs)
    end

    theorem translate[n:Nat](xs:Array[Integer,n],b:Integer):
        n>0 implies minimum(b+xs)==minimum(xs)+b
    proof
        assume n>0
        have minimum(b+xs)==b+minimum(xs) by Extrema::minTranslation(xs,b)
        show minimum(b+xs)==minimum(xs)+b by arithmetic
    end

    theorem maxTranslate[n:Nat](xs:Array[Integer,n],b:Integer):
        n>0 implies maximum(b+xs)==b+maximum(xs)
    proof
        show n>0 implies maximum(b+xs)==b+maximum(xs) by Extrema::maxTranslation(xs,b)
    end

    theorem equivalence[n:Nat](xs:Array[Integer,n],b:Integer):
        n>0 implies (all(b+xs>=0) iff b>=-minimum(xs))
    proof
        show n>0 implies (all(b+xs>=0) iff b>=-minimum(xs)) by Extrema::offsetBound(xs,b)
    end

    fun prefixed[n:Nat](xs:Array[Integer,n]) ensures minimum(concat([0],xs))<=0 do
        have minimum(concat([0],xs))<=concat([0],xs)[0] by Extrema::minimumBound(concat([0],xs),0)
    end

    fun suffixed[n:Nat](xs:Array[Integer,n]) ensures maximum(concat(xs,[toInteger(7)]))>=7 do
        have maximum(concat(xs,[toInteger(7)]))>=concat(xs,[toInteger(7)])[n]
            by Reduction::maximumGeItem(concat(xs,[toInteger(7)]),n)
    end

    theorem guarded[n:Nat](xs:Array[Integer,n]): n==0 or n>0
    proof
        case n==0 do
            show n==0 or n>0 by arithmetic
        else
            have minimum(xs)<=maximum(xs) by Extrema::bounds(xs)
            show n==0 or n>0 by arithmetic
        end
    end|}

let good =
  [
    integer_laws;
    "theorem lower[n:Nat](xs:Array[Nat,n]):n>0 implies minimum(xs)>=0 proof assume n>0 show \
     minimum(xs)>=0 by arithmetic end";
    "theorem singleton(x:Integer):minimum([x])==x and maximum([x])==x proof show minimum([x])==x \
     and maximum([x])==x by arithmetic end";
    "fun literal()ensures minimum([3,-7,11])==-7 ensures maximum([3,-7,11])==11 do end";
    {|import "../stdlib/extrema_laws.l" as Extrema
      fun bounded[n:Nat](xs:Array[I64,n],i:Nat)
          requires i<n
          ensures minimum(xs)<=xs[i]
          ensures maximum(xs)>=xs[i]
      do
          have minimum(xs)<=xs[i] and maximum(xs)>=xs[i] by Extrema::i64Bounds(xs,i)
      end

      fun current(b:borrow mut Buffer[Nat])
          requires bufferLength(b)>0
          ensures minimum(bufferValues(b))>=0
      do end

      fun fillValues(xs:borrow mut MutSlice[Nat])
          requires viewLength(xs)>0
          ensures minimum(values(xs))==7 and maximum(values(xs))==7
      do
          fill(xs,7)
          have forall item in values(xs). item==7 by arithmetic
          have minimum(values(xs))==7 and maximum(values(xs))==7 by Extrema::natConstant(values(xs),7)
      end

      theorem prefixMinimum[n:Nat](xs:Array[Integer,n],k:Nat): k<n implies minimum(take(k+1,xs))<=xs[k]
      proof
          assume k<n
          have minimum(take(k+1,xs))<=take(k+1,xs)[k] by Extrema::minimumBound(take(k+1,xs),k)
          show minimum(take(k+1,xs))<=xs[k] by arithmetic
      end

      fun snapshot(xs:borrow mut MutSlice[Nat])
          requires viewLength(xs)>0
          requires minimum(values(xs))==3
          ensures minimum(old(values(xs)))==3
          ensures minimum(values(xs))==7
      do
          fill(xs,7)
          have forall item in values(xs). item==7 by arithmetic
          have minimum(values(xs))==7 and maximum(values(xs))==7 by Extrema::natConstant(values(xs),7)
      end|};
  ]

let bad =
  [
    "fun empty(xs:Array[Integer,0])ensures minimum(xs)==minimum(xs)do end";
    "fun empty(xs:Array[Integer,0])ensures maximum(xs)==maximum(xs)do end";
    "fun absent[n:Nat](xs:Array[Integer,n])ensures minimum(xs)<=maximum(xs)do end";
    "theorem wrong[n:Nat](xs:Array[Integer,n]):n>0 implies minimum(xs)>=maximum(xs)proof assume \
     n>0 show minimum(xs)>=maximum(xs)by arithmetic end";
    "theorem wrong[n:Nat](xs:Array[Integer,n],i:Nat):i<n implies minimum(xs)==xs[i]proof assume \
     i<n show minimum(xs)==xs[i]by arithmetic end";
    "theorem wrong[n:Nat](xs:Array[Integer,n],b:Integer):n>0 implies minimum(xs+b)==minimum(xs)-b \
     proof assume n>0 show minimum(xs+b)==minimum(xs)-b by arithmetic end";
    "fun lower[n:Nat](xs:Array[Integer,n])requires n>0 ensures minimum(xs)>=0 do end";
    "fun outOfRange[n:Nat](xs:Array[Integer,n])requires n>0 ensures xs[n]>=minimum(xs)do end";
    "fun overflow[n:Nat](xs:Array[I64,n],b:I64)requires n>0 ensures minimum(xs+b)==minimum(xs)+b \
     do end";
    "fun literalOverflow()ensures minimum([9223372036854775807]+1)==-9223372036854775808 do end";
    "fun prefixOverflow()ensures minimum(concat([0],sums([9223372036854775807,1,-1])))<=0 do end";
    "fun stale(b:borrow mut Buffer[Nat])requires bufferLength(b)>0 do have minimum(bufferValues(b))>=0 \
     by arithmetic bufferTruncate(b,0)have minimum(bufferValues(b))>=0 by arithmetic end";
    "fun changed(xs:borrow mut MutSlice[Nat])requires viewLength(xs)>0 requires minimum(values(xs))==3 \
     ensures minimum(values(xs))==3 do fill(xs,7)end";
    "fun unused[n:Nat](xs:Array[Integer,n])requires n>0 do have minimum(xs)>=0 implies \
     maximum(xs)>=0 proof assume minimum(xs)>=0 show maximum(xs)>=0 by arithmetic end have \
     minimum(xs)>=0 by arithmetic end";
    "fun guard[n:Nat](xs:Array[Integer,n],b:Bool)requires b implies n>0 ensures \
     minimum(xs)<=maximum(xs)do end";
    "fun partial[n:Nat](xs:Array[Integer,n]) => (r:Integer)requires n>0 ensures r==sum(xs)do \
     return sum(take(n-1,xs))end";
    "fun overflow[n:Nat](xs:Array[I64,n])ensures sum(take(n,xs))==sum(xs)do end";
    "theorem scope[n:Nat](xs:Array[Integer,n]):(forall k in iota(n). \
     minimum(take(k+1,xs))>=0)implies n>0 proof assume forall k in iota(n). \
     minimum(take(k+1,xs))>=0 show n>0 by arithmetic end";
    "theorem scope[n:Nat](xs:Array[Integer,n]):(exists k in iota(n). \
     minimum(take(k+1,xs))>=0)implies minimum(xs)>=0 proof assume exists k in iota(n). \
     minimum(take(k+1,xs))>=0 show minimum(xs)>=0 by arithmetic end";
  ]

let good_program source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (e : Prove.evidence) ->
        if not (Prove.proved e) then Printf.eprintf "%s: %s\n%!" e.subject e.goal)
      report.goals;
  ensure (Prove.success report) source;
  ignore (Prove.admit program);
  program

let independent_models balance =
  let extrema =
    checked
      "fun extrema[n:Nat](xs:Array[I64,n]) => (r:(I64,I64))do return (minimum(xs),maximum(xs))end \
       fun feasible[n:Nat](xs:Array[Integer,n],opening:Integer) => (r:Bool)do return \
       all(opening+concat([0],sums(xs))>=0)end"
    |> Prove.admit
  in
  let template =
    Syntax.parse ~file:"literal-extrema-model.l"
      "theorem result():minimum(inputValues)==lowerValue and maximum(inputValues)==upperValue \
       proof show minimum(inputValues)==lowerValue and maximum(inputValues)==upperValue by \
       arithmetic end"
  in
  let theorem = List.hd template.theorems in
  let vector scalar values =
    Interpret.Vector (Array.of_list (List.map (fun v -> Interpret.Num (scalar, Z.of_int v)) values))
  in
  let rec vectors length =
    if length = 0 then [ [] ]
    else
      List.concat_map
        (fun tail -> List.map (fun head -> head :: tail) [ -4; -1; 2; 7 ])
        (vectors (length - 1))
  in
  for length = 0 to 4 do
    List.iter
      (fun values ->
        let sorted = List.sort Int.compare values in
        let result = Interpret.run extrema ~entry:"extrema" [ vector Syntax.I64 values ] in
        ensure
          (match (sorted, result) with
          | [], Error failure ->
              String.starts_with ~prefix:"BoundsError" failure.message
          | lower :: _, Ok value ->
              Interpret.display value = Printf.sprintf "(%d,%d)" lower (List.hd (List.rev sorted))
          | _ -> false)
          "extrema execution differs from independent sorted order";
        (match sorted with
        | [] -> ()
        | lower :: _ ->
            let upper = List.hd (List.rev sorted) in
            let rec expression (source : Syntax.expr) =
              let node =
                match source.node with
                | Syntax.Name "inputValues" ->
                    Syntax.Vector
                      (List.map
                         (fun n -> Syntax.expr source.span (Syntax.Number (Z.of_int n)))
                         values)
                | Syntax.Name "lowerValue" -> Syntax.Number (Z.of_int lower)
                | Syntax.Name "upperValue" -> Syntax.Number (Z.of_int upper)
                | Syntax.Call (f, args) -> Syntax.Call (expression f, List.map expression args)
                | Syntax.Binary (op, a, b) -> Syntax.Binary (op, expression a, expression b)
                | node -> node
              in
              { source with node }
            in
            let proof =
              List.map
                (function
                  | Syntax.Show (claim, reference) -> Syntax.Show (expression claim, reference)
                  | _ -> assert false)
                theorem.proof
            in
            let program =
              Elaborate.check
                {
                  template with
                  theorems =
                    [ { theorem with proposition = expression theorem.proposition; proof } ];
                }
            in
            ensure
              (Prove.success (Prove.run program))
              "literal extrema proof differs from sorted order");
        (* Search openings by executing each update, including the initial state. *)
        let feasible opening =
          let rec walk current = function
            | _ when current < 0 -> false
            | [] -> true
            | change :: rest -> walk (current + change) rest
          in
          walk opening values
        in
        let rec search opening = if feasible opening then opening else search (opening + 1) in
        let opening = search 0 in
        let final = opening + List.fold_left ( + ) 0 values in
        ensure
          (match
             Interpret.run balance ~entry:"applyChanges"
               [ vector Syntax.Integer values; Interpret.Num (Syntax.Integer, Z.of_int opening) ]
           with
          | Ok (Interpret.Num (_, actual)) -> Z.equal actual (Z.of_int final) && final >= 0
          | _ -> false)
          "verified balance loop differs from independent updates";
        ensure
          (match
             Interpret.run balance ~entry:"requiredOpening" [ vector Syntax.Integer values ]
           with
          | Ok (Interpret.Num (_, actual)) -> Z.equal actual (Z.of_int opening)
          | _ -> false)
          "required opening differs from independent update search";
        List.iter
          (fun candidate ->
            ensure
              (match
                 Interpret.run extrema ~entry:"feasible"
                   [
                     vector Syntax.Integer values; Interpret.Num (Syntax.Integer, Z.of_int candidate);
                   ]
               with
              | Ok (Interpret.Bool actual) ->
                  actual = feasible candidate && actual = (candidate >= opening)
              | _ -> false)
              "opening boundary differs from independent update search")
          [ opening - 1; opening; opening + 1 ])
      (vectors length)
  done

let () =
  List.iter (fun source -> ignore (good_program source)) good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source;
      if Core.proofs program <> [] then
        ensure
          (rejects (fun () -> Prove.admit program))
          ("unproved extrema claim admitted: " ^ source))
    bad;
  let balance = Modules.load ~file:"../examples/balance.l" |> Elaborate.check in
  ensure (Prove.success (Prove.run balance)) "opening balance proof";
  independent_models (Prove.admit balance);
  ensure
    (match Interpret.run (Prove.admit balance) ~entry:"main" [] with
    | Ok value -> Interpret.display value = "4"
    | _ -> false)
    "opening balance interpreter";
  let path = "../examples/extrema.l" in
  let program = L_language.Modules.load ~file:path |> Elaborate.check in
  let report = Prove.run program in
  ensure (Prove.success report) "extrema module example proof";
  let proof = Prove.json program report in
  ensure (Prove.replay program proof) "extrema replay";
  let stale =
    match proof with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-40" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "pre-extrema report replayed";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "shiftedNonnegative"
         && List.mem "theorem:ExtremaLaws::offsetBound" e.dependencies)
       report.goals)
    "extrema theorem import dependency";
  let admitted = Prove.admit program in
  with_file "" (fun output ->
      Emit_c.build ~reachable_only:true ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true
        admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure (status = Unix.WEXITED 0 && result = "(-7,11)" && errors = "") "extrema example native");
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (match expected with
            | Ok value -> status = Unix.WEXITED 0 && result = value && errors = ""
            | Error prefix ->
                status = Unix.WEXITED 2 && result = "" && String.starts_with ~prefix errors)
            "native extrema boundary domain"))
    [
      ("fun main() => (r:I64)do return minimum([])end", Error "BoundsError");
      ("fun main() => (r:I64)do return maximum([])end", Error "BoundsError");
      ( "fun main() => (r:(I64,I64))do return \
         (minimum([-9223372036854775808,9223372036854775807]),maximum([-9223372036854775808,9223372036854775807]))end",
        Ok "(-9223372036854775808,9223372036854775807)" );
      ("fun main() => (r:I64)do return minimum([9223372036854775807]+1)end", Error "Overflow");
      ( "fun main() => (r:I64)do return minimum(concat([0],sums([9223372036854775807,1,-1])))end",
        Error "Overflow" );
    ];
  with_file ".l" (fun source ->
      write source "fun main()do have minimum([1,2])>=2 by arithmetic end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "false extrema admission differs by command")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d finite extrema, prefix balance, domain, state, and replay checks passed\n"
    !checks
