open L_language
open Harness

let checked = parse_and_check ~file:"ordering.l"

let verified program =
  let admitted, pending = Prove.Admission.check program in
  let report = Lazy.force pending in
  let unresolved =
    List.filter_map
      (fun (goal : Prove.evidence) ->
        if Prove.proved goal then None else Some (goal.subject ^ ": " ^ goal.goal))
      report.goals
  in
  ensure (unresolved = []) (String.concat "\n" unresolved);
  (admitted, report)

let prove source = ignore (verified (checked source))

let good =
  [
    {|fun sortedPrefix[T:Ord,n:Nat](xs:Array[T,n],k:Nat) effects {}
        requires k<=n
        requires sorted(xs)
        ensures sorted(take(k,xs))
      do
        have forall i in iota(n). forall j in iota(n). i<j implies not (xs[j]<xs[i]) by arithmetic
        have forall i in iota(k). forall j in iota(k).
            i<j implies not (take(k,xs)[j]<take(k,xs)[i]) by arithmetic
      end|};
    "fun bound[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires sorted(xs)requires i<j requires j<n \
     ensures xs[i]<=xs[j]do end";
    "theorem definition[n:Nat](xs:Array[Integer,n]):sorted(xs)iff(forall i in iota(n).forall j in \
     iota(n).i<j implies xs[i]<=xs[j])proof show sorted(xs)iff(forall i in iota(n).forall j in \
     iota(n).i<j implies xs[i]<=xs[j])by arithmetic end";
    {|fun selected[n:Nat](xs:Array[I64,n],mask:Array[Bool,n]) => exists k:Nat.(r:Array[I64,k])
        requires sorted(xs)
        ensures sorted(r)
        ensures forall i in iota(k). forall j in iota(k). i<j implies r[i]<=r[j]
      do
        have forall i in iota(n). forall j in iota(n). i<j implies xs[i]<=xs[j] by arithmetic
        let result=compress(mask,xs)
        have forall i in iota(size(result)). forall j in iota(size(result)).
            i<j implies result[i]<=result[j] by arithmetic
        return result
      end|};
    {|fun nested[n:Nat](xs:Array[Nat,n],a:Array[Bool,n],b:Array[Bool,n]) => exists k:Nat.(r:Array[Nat,k])
        requires sorted(xs)
        ensures sorted(r)
      do
        have forall i in iota(n). forall j in iota(n). i<j implies xs[i]<=xs[j] by arithmetic
        let selected=compress(a,xs)
        have forall i in iota(size(selected)). forall j in iota(size(selected)).
            i<j implies selected[i]<=selected[j] by arithmetic
        let result=compress(compress(a,b),selected)
        have forall i in iota(size(result)). forall j in iota(size(result)).
            i<j implies result[i]<=result[j] by arithmetic
        return result
      end|};
    "fun empty(xs:Array[I64,0])ensures sorted(xs)do end";
    "fun singleton(xs:Array[Integer,1])ensures sorted(xs)do end";
    "fun literal()ensures sorted([-4,-4,7])do end";
    "fun frame[n:Nat](xs:Array[I64,n]) => (r:Array[I64,n])requires forall i in iota(n).forall j in \
     iota(n).i<j implies xs[i]<=xs[j]ensures sorted(r)do return xs end";
    {|fun selectedExplicit[n:Nat](xs:Array[I64,n],mask:Array[Bool,n]) => exists k:Nat.(r:Array[I64,k])
        requires forall i in iota(n). forall j in iota(n). i<j implies xs[i]<=xs[j]
        ensures sorted(r)
      do
        let result=compress(mask,xs)
        have forall i in iota(size(result)). forall j in iota(size(result)).
            i<j implies result[i]<=result[j] by arithmetic
        return result
      end|};
    "fun snapshot(xs:borrow mut MutSlice[Nat])requires viewLength(xs)==2 requires sorted(values(xs)) \
     ensures sorted(old(values(xs)))do viewWrite(xs,0,7)viewWrite(xs,1,3)end";
  ]

let bad =
  [
    "fun absent[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires i<j requires j<n ensures \
     xs[i]<=xs[j]do end";
    "fun reversed[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires sorted(xs)requires i<j requires j<n \
     ensures xs[i]>=xs[j]do end";
    "fun strict[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires sorted(xs)requires i<j requires j<n \
     ensures xs[i]<xs[j]do end";
    "fun arbitrary[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires sorted(xs)requires i<n requires j<n \
     ensures xs[i]<=xs[j]do end";
    "fun outside[n:Nat](xs:Array[I64,n])requires sorted(xs)requires n>0 ensures xs[0]<=xs[n]do end";
    "fun literal()ensures sorted([7,-4,-4])do end";
    "fun changed() => (r:Array[I64,2])ensures sorted(r)do var xs=[1,2]have sorted(xs)by arithmetic \
     xs:=[2,1]return xs end";
    "fun shape[n:Nat](xs:Array[I64,n],mask:Array[Bool,3])requires sorted(xs)ensures \
     sorted(compress(mask,xs))do end";
    "fun stale(xs:borrow mut MutSlice[Nat])requires viewLength(xs)==2 requires \
     sorted(values(xs))ensures sorted(values(xs))do viewWrite(xs,0,7)viewWrite(xs,1,3)end";
    "fun shadow[n:Nat](xs:Array[I64,n]) => (r:Array[I64,n])ensures sorted(r)do let \
     sort=fun(x:Array[I64,n])=>x return sort(xs)end";
  ]

let sort_clients =
  {|
import "../stdlib/ordering.l" as Ordering

fun ordered[n:Nat](xs:Array[I64,n]) => (r:Bool) do return sorted(xs) end
fun explicit[n:Nat](xs:Array[I64,n]) => (r:Bool) do
    return forall i in iota(n). forall j in iota(n). i<j implies xs[i]<=xs[j]
end
fun selected[n:Nat](xs:Array[I64,n],mask:Array[Bool,n]) => exists k:Nat. (r:Array[I64,k]) do
    return compress(mask,Ordering::sort(xs))
end
fun permutation[n:Nat](xs:Array[I64,n]) => (r:Array[Nat,n])
    ensures forall i in iota(n). r[i]<n
    ensures forall i in iota(n). forall j in iota(n). i!=j implies r[i]!=r[j]
do
    return Ordering::grade(xs)
end

theorem sortedPrefixes[n:Nat](xs:Array[I64,n]):
    sorted(xs) implies forall k in iota(n+1). sorted(take(k,xs))
proof
    assume sorted(xs)
    have forall i in iota(n). forall j in iota(n). i<j implies xs[i]<=xs[j] by arithmetic
    have forall k in iota(n+1). forall i in iota(k). forall j in iota(k).
        i<j implies take(k,xs)[i]<=take(k,xs)[j] by arithmetic
    show forall k in iota(n+1). sorted(take(k,xs)) by arithmetic
end

fun scope[n:Nat](xs:Array[I64,n]) => (r:Array[I64,n])
    ensures forall k in iota(n+1). sorted(take(k,r))
do
    let result=Ordering::sort(xs)
    have forall k in iota(n+1). sorted(take(k,result)) by sortedPrefixes(result)
    return result
end
|}

let independent_models runtime =
  let template =
    Syntax.parse ~file:"ordering-model.l" "fun entry()ensures sorted(inputValues)do end"
  in
  let fn = List.hd template.functions in
  let rec vectors length =
    if length = 0 then [ [] ]
    else
      List.concat_map
        (fun tail -> List.map (fun head -> head :: tail) [ -4; 0; 7 ])
        (vectors (length - 1))
  in
  for length = 0 to 4 do
    List.iter
      (fun values ->
        let array = Array.of_list values in
        let ordered = ref true in
        for i = 0 to length - 1 do
          for j = i + 1 to length - 1 do
            if array.(i) > array.(j) then ordered := false
          done
        done;
        let vector =
          Interpret.Vector (Array.map (fun n -> Interpret.Num (Syntax.I64, Z.of_int n)) array)
        in
        List.iter
          (fun entry ->
            ensure
              (match Interpret.run runtime ~entry [ vector ] with
              | Ok (Interpret.Bool result) -> result = !ordered
              | _ -> false)
              "ordering runtime differs from independent pair model")
          [ "ordered"; "explicit" ];
        let expected_indices =
          List.stable_sort (fun i j -> Int.compare array.(i) array.(j)) (List.init length Fun.id)
        in
        ensure
          (match Interpret.run runtime ~entry:"permutation" [ vector ] with
          | Ok (Interpret.Vector actual) ->
              Array.to_list actual
              = List.map (fun index -> Interpret.Num (Syntax.Nat, Z.of_int index)) expected_indices
          | _ -> false)
          "grade differs from the independent stable permutation model";
        for mask_bits = 0 to (1 lsl length) - 1 do
          let mask = List.init length (fun index -> mask_bits land (1 lsl index) <> 0) in
          let expected =
            List.sort Int.compare values
            |> List.mapi (fun index value -> if List.nth mask index then Some value else None)
            |> List.filter_map Fun.id
          in
          let mask_value =
            Interpret.Vector (Array.of_list (List.map (fun bit -> Interpret.Bool bit) mask))
          in
          ensure
            (match Interpret.run runtime ~entry:"selected" [ vector; mask_value ] with
            | Ok (Interpret.Vector actual) ->
                Array.to_list actual
                = List.map (fun value -> Interpret.Num (Syntax.I64, Z.of_int value)) expected
            | _ -> false)
            "sorted selection differs from independent sorting/filtering model"
        done;
        let rec expression (term : Syntax.expr) =
          let node =
            match term.node with
            | Syntax.Name "inputValues" ->
                Syntax.Vector
                  (List.map (fun n -> Syntax.expr term.span (Syntax.Number (Z.of_int n))) values)
            | Syntax.Call (f, args) -> Syntax.Call (expression f, List.map expression args)
            | node -> node
          in
          { term with node }
        in
        if values <> [] then
          let program =
            Elaborate.check
              { template with functions = [ { fn with ensures = List.map expression fn.ensures } ] }
          in
          ensure
            (Prove.success (Prove.run program) = !ordered)
            "ordering proof differs from independent pair model")
      (vectors length)
  done

let () =
  List.iter prove good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source)
    bad;
  let imported = Modules.load ~file:"../examples/ordering.l" |> Elaborate.check in
  let imported_runtime, imported_report = verified imported in
  ensure
    (List.exists
       (fun (entry : Prove.evidence) ->
         entry.subject = "selectedOrder"
         && List.mem "theorem:OrderingLaws::selected" entry.dependencies)
       imported_report.goals)
    "ordering theorem transitive dependencies";
  let imported_record = Prove.json imported imported_report in
  ensure (Prove.replay imported imported_record) "imported ordering replay";
  let model_runtime, _ = verified (checked sort_clients) in
  independent_models model_runtime;
  let program = Modules.load ~file:"../examples/positive_sorted.l" |> Elaborate.check in
  let program_runtime, report = verified program in
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true program_runtime
        ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "[2,3,3]" && errors = "")
        "quantified sorting example native");
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true imported_runtime
        ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "[-4,7,7]" && errors = "")
        "imported ordering example native");
  with_file ".l" (fun source ->
      let channel = open_out_bin source in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () -> output_string channel "fun main()do have sorted([7,-4])by arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "false ordering claim admitted by CLI mode")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  let record = Prove.json program report in
  ensure (Prove.replay program record) "ordering replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-41" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "pre-ordering rule report replayed";
  Printf.printf
    "%d ordering definition, selection, scope, model, replay, and native checks passed\n" !checks
