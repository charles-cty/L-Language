open L_language
open Harness

let checked source =
  parse_and_check ~file:"parent-vectors.l"
    ("import \"../stdlib/parent_vectors.l\" as ParentVectors\n" ^ source)

let good =
  [
    "theorem descent[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):(forall item in p. item<n) \
     implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k>0 implies \
     p[i]!=i implies d[ParentVectors::ancestorAt(p,i,k)]<d[i] proof assume (forall item in p. \
     item<n) assume forall j in iota(n). p[j]==j or d[p[j]]<d[j] assume i<n assume k>0 assume \
     p[i]!=i have (d[ParentVectors::ancestorAt(p,i,k)]<d[i] iff true) by \
     ParentVectors::strictlyBelow(p,d,i,k) show d[ParentVectors::ancestorAt(p,i,k)]<d[i] by \
     arithmetic end";
    "theorem rename[n:Nat](p:Array[Nat,n],q:Array[Nat,n],f:Array[Nat,n],i:Nat,k:Nat):(forall item \
     in p. item<n) implies (forall item in q. item<n) implies (forall item in f. item<n) implies \
     (forall j in iota(n). q[f[j]]==f[p[j]]) implies i<n implies \
     f[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(q,f[i],k) proof assume (forall \
     item in p. item<n) assume (forall item in q. item<n) assume (forall item in f. item<n) assume \
     forall j in iota(n). q[f[j]]==f[p[j]] assume i<n have \
     (f[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(q,f[i],k)) iff true by \
     ParentVectors::renameSteps(p,q,f,i,k) show \
     f[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(q,f[i],k) by arithmetic end";
    "theorem compose[n:Nat](p:Array[Nat,n],i:Nat,a:Nat,b:Nat):(forall item in p. item<n) implies \
     i<n implies \
     ParentVectors::ancestorAt(p,ParentVectors::ancestorAt(p,i,a),b)==ParentVectors::ancestorAt(p,i,a+b) \
     proof assume (forall item in p. item<n) assume i<n show \
     ParentVectors::ancestorAt(p,ParentVectors::ancestorAt(p,i,a),b)==ParentVectors::ancestorAt(p,i,a+b) \
     by ParentVectors::composeSteps(p,i,a,b) end";
    "theorem range[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):(forall item in p. item<n) implies i<n \
     implies ParentVectors::ancestorAt(p,i,k)<n proof assume (forall item in p. item<n) assume i<n \
     show ParentVectors::ancestorAt(p,i,k)<n by arithmetic end";
    "theorem self[n:Nat](p:Array[Nat,n],i:Nat):(forall item in p. item<n) implies i<n implies \
     ParentVectors::ancestor(p,i,i) proof assume (forall item in p. item<n) assume i<n show \
     ParentVectors::ancestor(p,i,i) by ParentVectors::reflexive(p,i) end";
    "theorem reached[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):(forall item in p. item<n) implies i<n \
     implies ParentVectors::ancestor(p,i,ParentVectors::ancestorAt(p,i,k)) proof assume (forall \
     item in p. item<n) assume i<n show \
     ParentVectors::ancestor(p,i,ParentVectors::ancestorAt(p,i,k)) by arithmetic end";
    "theorem saturated[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):(forall item in p. \
     item<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k>=n \
     implies p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) proof assume \
     (forall item in p. item<n) assume forall j in iota(n). p[j]==j or d[p[j]]<d[j] assume i<n \
     assume k>=n show p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) by \
     ParentVectors::stablePowers(p,d,i,k) end";
    "theorem lastEdge[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):(forall item in p. item<n) \
     implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k+1>=n implies \
     ParentVectors::ancestorAt(p,i,k+1)==ParentVectors::ancestorAt(p,i,k) proof assume (forall \
     item in p. item<n) assume forall j in iota(n). p[j]==j or d[p[j]]<d[j] assume i<n assume \
     k+1>=n show ParentVectors::ancestorAt(p,i,k+1)==ParentVectors::ancestorAt(p,i,k) by \
     arithmetic end";
  ]

let bad =
  [
    "theorem rootDescent[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):(forall item in p. \
     item<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k>0 \
     implies d[ParentVectors::ancestorAt(p,i,k)]<d[i] proof assume (forall item in p. item<n) \
     assume forall j in iota(n). p[j]==j or d[p[j]]<d[j] assume i<n assume k>0 show \
     d[ParentVectors::ancestorAt(p,i,k)]<d[i] by arithmetic end";
    "theorem wrongGraph[n:Nat](p:Array[Nat,n],q:Array[Nat,n],f:Array[Nat,n],i:Nat,k:Nat):(forall \
     item in p. item<n) implies (forall item in q. item<n) implies (forall item in f. item<n) \
     implies (forall j in iota(n). q[f[j]]==p[f[j]]) implies i<n implies \
     f[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(q,f[i],k) proof assume (forall \
     item in p. item<n) assume (forall item in q. item<n) assume (forall item in f. item<n) assume \
     forall j in iota(n). q[f[j]]==p[f[j]] assume i<n show \
     f[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(q,f[i],k) by arithmetic end";
    "theorem noGraph[n:Nat](p:Array[Nat,n],q:Array[Nat,n],f:Array[Nat,n],i:Nat,k:Nat):(forall item \
     in p. item<n) implies (forall item in q. item<n) implies (forall item in f. item<n) implies \
     i<n implies f[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(q,f[i],k) proof \
     assume (forall item in p. item<n) assume (forall item in q. item<n) assume (forall item in f. \
     item<n) assume i<n show \
     f[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(q,f[i],k) by arithmetic end";
    "theorem noBound[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):i<n implies \
     ParentVectors::ancestorAt(p,i,k)<n proof assume i<n show ParentVectors::ancestorAt(p,i,k)<n \
     by arithmetic end";
    "theorem cycle[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):(forall item in p. item<n) implies i<n \
     implies k>=n implies p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) \
     proof assume (forall item in p. item<n) assume i<n assume k>=n show \
     p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) by arithmetic end";
    "theorem short[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):(forall item in p. item<n) \
     implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k+2>=n implies \
     p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) proof assume (forall \
     item in p. item<n) assume forall j in iota(n). p[j]==j or d[p[j]]<d[j] assume i<n assume \
     k+2>=n show p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) by \
     arithmetic end";
    "theorem nonstrict[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):(forall item in p. \
     item<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<=d[j]) implies i<n implies k>=n \
     implies p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) proof assume \
     (forall item in p. item<n) assume forall j in iota(n). p[j]==j or d[p[j]]<=d[j] assume i<n \
     assume k>=n show p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) by \
     arithmetic end";
    "theorem wrongDepth[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):(forall item in p. \
     item<n) implies (forall j in iota(n). p[j]==j or d[j]<d[j]+1) implies i<n implies k>=n \
     implies p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) proof assume \
     (forall item in p. item<n) assume forall j in iota(n). p[j]==j or d[j]<d[j]+1 assume i<n \
     assume k>=n show p[ParentVectors::ancestorAt(p,i,k)]==ParentVectors::ancestorAt(p,i,k) by \
     arithmetic end";
    "theorem unrelated[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):(forall item in p. \
     item<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k>=n \
     implies ParentVectors::ancestorAt(p,i,k)==i proof assume (forall item in p. item<n) assume \
     forall j in iota(n). p[j]==j or d[p[j]]<d[j] assume i<n assume k>=n show \
     ParentVectors::ancestorAt(p,i,k)==i by arithmetic end";
    "theorem invalid():ParentVectors::ancestorAt([0,2],0,0)==0 proof show \
     ParentVectors::ancestorAt([0,2],0,0)==0 by reflexivity end";
    "theorem empty():ParentVectors::ancestorAt(iota(0),0,0)==0 proof show \
     ParentVectors::ancestorAt(iota(0),0,0)==0 by reflexivity end";
    "theorem wrongStep[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):(forall item in p. item<n) implies i<n \
     implies ParentVectors::ancestorAt(p,i,k+1)==ParentVectors::ancestorAt(p,i,k) proof assume \
     (forall item in p. item<n) assume i<n show \
     ParentVectors::ancestorAt(p,i,k+1)==ParentVectors::ancestorAt(p,i,k) by arithmetic end";
    "fun wrong[n:Nat](p:Array[Nat,n],d:Array[Nat,n]) => (r:Array[Nat,n]) requires (forall item in \
     p. item<n) requires forall j in iota(n). p[j]==j or d[p[j]]<d[j] ensures p[r]==r do return \
     iota(n) end";
    "theorem nonuniform[n:Nat](p:Array[Nat,n],q:Array[Nat,n],i:Nat):(forall item in p. item<n) \
     implies (forall item in q. item<n) implies (forall j in iota(n). \
     q[j]==ParentVectors::ancestorAt(p,j,j)) implies i<n implies \
     q[q[i]]==ParentVectors::ancestorAt(p,i,i+i) proof assume (forall item in p. item<n) assume \
     (forall item in q. item<n) assume forall j in iota(n). q[j]==ParentVectors::ancestorAt(p,j,j) \
     assume i<n show q[q[i]]==ParentVectors::ancestorAt(p,i,i+i) by arithmetic end";
  ]

let () =
  let positive = checked (String.concat "\n" good) in
  let positive_report = Prove.run positive in
  ensure (Prove.success positive_report) "parent vector source theorems";
  let errors = Prove.run (checked (String.concat "\n" bad)) in
  List.iter
    (fun subject ->
      ensure
        (List.exists
           (fun (goal : Prove.evidence) -> goal.subject = subject && not (Prove.proved goal))
           errors.goals)
        ("proved invalid parent vector claim: " ^ subject))
    [
      "rootDescent";
      "wrongGraph";
      "noGraph";
      "noBound";
      "cycle";
      "short";
      "nonstrict";
      "wrongDepth";
      "unrelated";
      "invalid";
      "empty";
      "wrongStep";
      "wrong";
      "nonuniform";
    ];
  let forest = Modules.load ~file:"../examples/forest.l" |> Elaborate.check in
  let admitted, report = Prove.Admission.verify_open forest in
  let report = Lazy.force report in
  ensure (Prove.success report) "forest example proof";
  let record = Prove.admitted_json admitted report in
  ensure (Prove.replay forest record) "forest replay";
  List.iter
    (fun name ->
      ensure
        (List.exists
           (fun (goal : Prove.evidence) ->
             List.mem ("theorem:ParentVectors::" ^ name) goal.dependencies)
           report.goals)
        ("missing forest dependency " ^ name))
    [ "stablePowers"; "visitsPower"; "composeSteps" ];
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-25" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay forest old)) "old forest replay accepted";
  let forest = admitted in
  ensure (interpreted forest = Ok "[0,0,0,3,3]") "forest interpreter";
  ensure (native forest = Ok "[0,0,0,3,3]") "forest sanitized native";
  List.iter
    (fun (parent, depth, expected) ->
      with_file ".native" (fun output ->
          let status, _, errors =
            execute "../bin/main.exe"
              [
                "build";
                "../examples/forest.l";
                "--entry";
                "forestRoots";
                "--arg";
                parent;
                "--arg";
                depth;
                "--sanitize";
                "--runtime";
                "../runtime/l_runtime.h";
                "-o";
                output;
              ]
          in
          ensure (status = Unix.WEXITED 0) ("forest native entry build: " ^ errors);
          let status, value, errors = execute output [] in
          ensure
            (status = Unix.WEXITED 0 && value = expected && errors = "")
            "forest empty/singleton/shuffled native entry"))
    [ ("[]", "[]", "[]"); ("[0]", "[0]", "[0]"); ("[2,1,1,0]", "[2,0,1,3]", "[1,1,1,1]") ];
  let model =
    checked
      "fun at[n:Nat](p:Array[Nat,n],i:Nat,k:Nat) => (r:Nat) requires (forall item in p. item<n) \
       requires i<n do return ParentVectors::ancestorAt(p,i,k) end fun \
       reachable[n:Nat](p:Array[Nat,n],i:Nat,j:Nat) => (r:Bool) requires (forall item in p. \
       item<n) requires i<n requires j<n do return ParentVectors::ancestor(p,i,j) end"
    |> Prove.admit
  in
  let nat value = Interpret.Num (Syntax.Nat, Z.of_int value) in
  let vector p = Interpret.Vector (Array.map nat p) in
  let random = Random.State.make [| 0x50415245; 0x4e5453 |] in
  for n = 1 to 12 do
    for _sample = 1 to 4 do
      let parent = Array.init n (fun _ -> Random.State.int random n) in
      for start = 0 to n - 1 do
        let current = ref start in
        let seen = Array.make n false in
        for step = 0 to (2 * n) + 1 do
          ensure
            (Interpret.run model ~entry:"at" [ vector parent; nat start; nat step ]
            = Ok (nat !current))
            "independent repeated-parent model";
          if step < n then seen.(!current) <- true;
          current := parent.(!current)
        done;
        for target = 0 to n - 1 do
          ensure
            (Interpret.run model ~entry:"reachable" [ vector parent; nat start; nat target ]
            = Ok (Interpret.Bool seen.(target)))
            "independent finite reachability model"
        done
      done;
      let parent = Array.init n (fun i -> Random.State.int random (i + 1)) in
      let depth = Array.make n 0 in
      for i = 0 to n - 1 do
        if parent.(i) <> i then depth.(i) <- depth.(parent.(i)) + 1
      done;
      let permutation = Array.init n Fun.id in
      for i = n - 1 downto 1 do
        let j = Random.State.int random (i + 1) in
        let previous = permutation.(i) in
        permutation.(i) <- permutation.(j);
        permutation.(j) <- previous
      done;
      let relabeled = Array.make n 0 and heights = Array.make n 0 and roots = Array.make n 0 in
      for i = 0 to n - 1 do
        relabeled.(permutation.(i)) <- permutation.(parent.(i));
        heights.(permutation.(i)) <- depth.(i);
        let rec root node = if parent.(node) = node then node else root parent.(node) in
        roots.(permutation.(i)) <- permutation.(root i)
      done;
      ensure
        (Interpret.run forest ~entry:"forestRoots" [ vector relabeled; vector heights ]
        = Ok (vector roots))
        "independent shuffled-forest roots model";
      for start = 0 to n - 1 do
        let current = ref start in
        for step = 0 to (2 * n) + 1 do
          ensure
            (Interpret.run model ~entry:"at" [ vector relabeled; nat permutation.(start); nat step ]
            = Ok (nat permutation.(!current)))
            "independent renumbering model";
          current := parent.(!current)
        done
      done
    done
  done;
  ensure
    (Interpret.run forest ~entry:"forestRoots" [ vector [||]; vector [||] ] = Ok (vector [||]))
    "empty forest model";
  (* Enumerate every total parent function on up to four nodes. Compute the
     certificate and roots by independent single-edge walks with cycle marks. *)
  for n = 1 to 4 do
    let parent = Array.make n 0 in
    let rec enumerate index =
      if index < n then
        for target = 0 to n - 1 do
          parent.(index) <- target;
          enumerate (index + 1)
        done
      else
        let depths = Array.make n 0 and roots = Array.make n 0 and acyclic = ref true in
        for start = 0 to n - 1 do
          let seen = Array.make n false in
          let rec walk current distance =
            if parent.(current) = current then (current, distance)
            else if seen.(current) then (
              acyclic := false;
              (current, distance))
            else (
              seen.(current) <- true;
              walk parent.(current) (distance + 1))
          in
          let root, depth = walk start 0 in
          roots.(start) <- root;
          depths.(start) <- depth
        done;
        if !acyclic then (
          ensure
            (Interpret.run forest ~entry:"forestRoots" [ vector parent; vector depths ]
            = Ok (vector roots))
            "exhaustive small forest roots";
          for start = 0 to n - 1 do
            let current = ref start in
            for _step = 1 to n - 1 do
              current := parent.(!current)
            done;
            ensure
              (!current = roots.(start) && parent.(!current) = !current)
              "independent n-minus-one finite forest bound"
          done)
    in
    enumerate 0
  done;
  let boundaries =
    [
      ("zeroSteps", "Nat", "return ParentVectors::ancestorAt([0,0,1],2,0)", "2");
      ( "eagerArgument",
        "Nat",
        "var calls:Nat=0 let yes=ParentVectors::ancestor(do calls:=calls+1 return [0,0] end,1,0) \
         return if yes then calls else 0 end",
        "1" );
      ("twoEdges", "Nat", "return ParentVectors::ancestorAt([0,0,1],2,2)", "0");
      ("cyclePower", "Nat", "return ParentVectors::ancestorAt([1,0],0,5)", "1");
      ("ancestorFound", "Bool", "return ParentVectors::ancestor([0,0,1,3],2,0)", "true");
      ("otherRoot", "Bool", "return ParentVectors::ancestor([0,0,1,3],2,3)", "false");
      ("reachableCycle", "Bool", "return ParentVectors::ancestor([1,0],0,1)", "true");
      ("unreachableCycle", "Bool", "return ParentVectors::ancestor([1,0,2],0,2)", "false");
      ("oneEdge", "Nat", "return ParentVectors::ancestorAt([0,0,1],2,1)", "1");
      ("selfAncestor", "Bool", "return ParentVectors::ancestor([0],0,0)", "true");
      ("shadow", "Nat", "return ancestorAt([0],0,7)", "19");
    ]
  in
  let declarations =
    boundaries
    |> List.map (fun (name, typ, body, _) ->
           Printf.sprintf "fun %s() => (r:%s) do %s end" name typ body)
    |> String.concat "\n"
  in
  let result_type = List.map (fun (_, typ, _, _) -> typ) boundaries |> String.concat "," in
  let calls = List.map (fun (name, _, _, _) -> name ^ "()") boundaries |> String.concat "," in
  let source =
    Printf.sprintf
      "fun ancestorAt(p:Array[Nat,1],i:Nat,k:Nat) => (r:Nat) do return 19 end %s fun main() => \
       (r:(%s)) do return (%s) end"
      declarations result_type calls
  in
  let boundary_program = checked source |> Prove.admit in
  List.iter
    (fun (entry, _, _, expected) ->
      ensure (interpreted ~entry boundary_program = Ok expected) ("ancestry interpreter " ^ entry))
    boundaries;
  let expected = List.map (fun (_, _, _, value) -> value) boundaries |> String.concat "," in
  expected_native ~expected:(Ok ("(" ^ expected ^ ")")) boundary_program;
  List.iter
    (fun source ->
      ensure (rejects (fun () -> checked source |> Prove.admit)) "invalid ancestry call admitted")
    [
      "fun main() => (r:Nat) do return ParentVectors::ancestorAt([0,2],0,0) end";
      "fun main() => (r:Bool) do return ParentVectors::ancestor([0,2],0,0) end";
      "fun main() => (r:Nat) do return ParentVectors::ancestorAt(iota(0),0,0) end";
      "fun main() => (r:Bool) do return ParentVectors::ancestor([0],0,1) end";
    ];
  let limited =
    checked "fun main() => (r:Nat) do return ParentVectors::ancestorAt([0],0,1000) end"
    |> Prove.admit
  in
  let limits = { Interpret.default_limits with steps = 80 } in
  let exhausted = function
    | Error message -> String.starts_with ~prefix:"ResourceExhausted: step budget" message
    | _ -> false
  in
  ensure (exhausted (interpreted ~limits limited)) "ancestry interpreter traversal budget";
  ensure (exhausted (native ~limits limited)) "ancestry native traversal budget";
  with_file ".l" (fun path ->
      List.iter
        (fun invalid ->
          write path invalid;
          let program = L_language.Modules.load ~file:path |> Elaborate.check in
          ensure (rejects (fun () -> Prove.admit program)) "invalid forest certificate admitted";
          with_file ".native" (fun output ->
              List.iter
                (fun arguments ->
                  let status, _, _ = execute "../bin/main.exe" arguments in
                  ensure (status = Unix.WEXITED 1) "invalid forest certificate CLI admission")
                [
                  [ "check"; path ];
                  [ "run"; path ];
                  [ "build"; path; "-o"; output ];
                  [ "build"; path; "--development"; "-o"; output ];
                ]))
        [
          "fun validate[n:Nat](p:Array[Nat,n],d:Array[Nat,n]) requires (forall item in p. item<n) \
           requires forall j in iota(n). p[j]==j or d[p[j]]<d[j] do return () end fun main() do \
           validate([1,0],[0,0]) end";
          "fun validate[n:Nat](p:Array[Nat,n],d:Array[Nat,n]) requires (forall item in p. item<n) \
           requires forall j in iota(n). p[j]==j or d[p[j]]<d[j] do return () end fun main() do \
           validate([0,2],[0,1]) end";
          "fun validate[n:Nat](p:Array[Nat,n],d:Array[Nat,n]) requires (forall item in p. item<n) \
           requires forall j in iota(n). p[j]==j or d[p[j]]<d[j] do return () end fun main() do \
           validate([0,0],[1,0]) end";
        ]);
  let client =
    checked
      "fun main() => (r:Nat) do have \
       (ParentVectors::ancestor([0,0],1,ParentVectors::ancestorAt([0,0],1,7)) iff true) by \
       ParentVectors::visitsPower([0,0],1,7) return 19 end"
    |> proved
  in
  ensure (native client = Ok "19") "erased imported ancestry proof";
  Printf.printf "%d parent-vector, ancestry, forest, replay, and native checks passed\n" !checks
