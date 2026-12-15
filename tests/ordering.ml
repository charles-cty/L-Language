open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"ordering.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let prove source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (entry : Prove.evidence) ->
        if not (Prove.proved entry) then Printf.eprintf "%s: %s\n%!" entry.subject entry.goal)
      report.goals;
  ensure (Prove.success report) source;
  ignore (Prove.admit program);
  program

let good =
  [
    "fun bound[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires sorted(xs)requires i<j requires j<n ensures \
     xs[i]<=xs[j]do end";
    "theorem definition[n:Nat](xs:Array[Integer,n]):sorted(xs)iff(forall i in iota(n).forall j in \
     iota(n).i<j implies xs[i]<=xs[j])proof show sorted(xs)iff(forall i in iota(n).forall j in \
     iota(n).i<j implies xs[i]<=xs[j])by arithmetic end";
    "fun selected[n:Nat](xs:Array[I64,n],mask:Array[Bool,n]) => exists k:Nat.(r:Array[I64,k])requires \
     sorted(xs)ensures sorted(r)ensures forall i in iota(k).forall j in iota(k).i<j implies \
     r[i]<=r[j]do return compress(mask,xs)end";
    "fun nested[n:Nat](xs:Array[Nat,n],a:Array[Bool,n],b:Array[Bool,n]) => exists k:Nat.(r:Array[Nat,k])requires \
     sorted(xs)ensures sorted(r)do let selected=compress(a,xs)return \
     compress(compress(a,b),selected)end";
    "fun empty(xs:Array[I64,0])ensures sorted(xs)do end";
    "fun singleton(xs:Array[Integer,1])ensures sorted(xs)do end";
    "fun literal()ensures sorted([-4,-4,7])do end";
    "fun frame[n:Nat](xs:Array[I64,n]) => (r:Array[I64,n])requires forall i in iota(n).forall j in \
     iota(n).i<j implies xs[i]<=xs[j]ensures sorted(r)do return xs end";
    "fun selectedExplicit[n:Nat](xs:Array[I64,n],mask:Array[Bool,n]) => exists k:Nat.(r:Array[I64,k])requires \
     forall i in iota(n).forall j in iota(n).i<j implies xs[i]<=xs[j]ensures sorted(r)do return \
     compress(mask,xs)end";
    "fun snapshot(xs:borrow MutSlice[Nat])requires viewLength(xs)==2 requires sorted(values(xs)) \
     ensures sorted(old(values(xs)))do viewWrite(xs,0,7)viewWrite(xs,1,3)end";
    "theorem scope[n:Nat](xs:Array[I64,n]):forall k in iota(n+1).sorted(take(k,sort(xs)))proof show \
     forall k in iota(n+1).sorted(take(k,sort(xs)))by arithmetic end";
  ]

let bad =
  [
    "fun absent[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires i<j requires j<n ensures xs[i]<=xs[j]do end";
    "fun reversed[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires sorted(xs)requires i<j requires j<n ensures \
     xs[i]>=xs[j]do end";
    "fun strict[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires sorted(xs)requires i<j requires j<n ensures \
     xs[i]<xs[j]do end";
    "fun arbitrary[n:Nat](xs:Array[I64,n],i:Nat,j:Nat)requires sorted(xs)requires i<n requires j<n \
     ensures xs[i]<=xs[j]do end";
    "fun outside[n:Nat](xs:Array[I64,n])requires sorted(xs)requires n>0 ensures xs[0]<=xs[n]do end";
    "fun literal()ensures sorted([7,-4,-4])do end";
    "fun changed() => (r:Array[I64,2])ensures sorted(r)do var xs=[1,2]have sorted(xs)by arithmetic \
     xs:=[2,1]return xs end";
    "fun shape[n:Nat](xs:Array[I64,n],mask:Array[Bool,3])requires sorted(xs)ensures sorted(compress(mask,xs))do \
     end";
    "fun stale(xs:borrow MutSlice[Nat])requires viewLength(xs)==2 requires \
     sorted(values(xs))ensures sorted(values(xs))do viewWrite(xs,0,7)viewWrite(xs,1,3)end";
    "fun shadow[n:Nat](xs:Array[I64,n]) => (r:Array[I64,n])ensures sorted(r)do let sort=fun(x:Array[I64,n])=>x \
     return sort(xs)end";
  ]

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-ordering-" suffix in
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

let independent_models () =
  let runtime =
    checked
      "fun ordered[n:Nat](xs:Array[I64,n]) => (r:Bool)do return sorted(xs)end fun \
       explicit[n:Nat](xs:Array[I64,n]) => (r:Bool)do return forall i in iota(n).forall j in \
       iota(n).i<j implies xs[i]<=xs[j]end fun selected[n:Nat](xs:Array[I64,n],mask:Array[Bool,n]) => \
       exists k:Nat.(r:Array[I64,k])do return compress(mask,sort(xs))end"
    |> Prove.admit
  in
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
  List.iter (fun source -> ignore (prove source)) good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source)
    bad;
  independent_models ();
  let source = read "../examples/positive_sorted.l" in
  let program = prove source in
  let report = Prove.run program in
  ensure
    (List.exists
       (fun (entry : Prove.evidence) -> List.mem "trusted finite ordering rules" entry.dependencies)
       report.goals)
    "ordering evidence dependency";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "ordering replay";
  let imported = L_language.Modules.load ~file:"../examples/ordering.l" |> Elaborate.check in
  let imported_report = Prove.run imported in
  ensure (Prove.success imported_report) "imported ordering theorem example";
  ensure
    (List.exists
       (fun (entry : Prove.evidence) ->
         entry.subject = "selectedOrder"
         && List.mem "theorem:OrderingLaws::selected" entry.dependencies
         && List.mem "trusted finite ordering rules" entry.dependencies)
       imported_report.goals)
    "ordering theorem transitive dependencies";
  let imported_record = Prove.json imported imported_report in
  ensure (Prove.replay imported imported_record) "imported ordering replay";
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
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true (Prove.admit program)
        ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "[2,3,3]" && errors = "")
        "quantified sorting example native");
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true (Prove.admit imported)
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
  Printf.printf
    "%d ordering definition, selection, scope, model, replay, and native checks passed\n" !checks
