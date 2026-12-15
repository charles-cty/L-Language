open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"parent-vectors.l" source

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-parent-vectors-" suffix in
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

let native ?(limits = Interpret.default_limits) program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true ~limits
        program ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, output, "" -> Ok output
      | Unix.WEXITED 2, "", error -> Error error
      | _, output, error -> failwith ("native parent vectors: " ^ output ^ error))

let interpreted ?(limits = Interpret.default_limits) program =
  match Interpret.run ~limits program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error error -> Error error.message

let good =
  [
    "theorem descent[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies (forall j in iota(n). \
     p[j]==j or d[p[j]]<d[j]) implies i<n implies k>0 implies p[i]!=i implies \
     d[ancestorAt(p,i,k)]<d[i] proof assume all(p<n) assume forall j in iota(n). p[j]==j or \
     d[p[j]]<d[j] assume i<n assume k>0 assume p[i]!=i show d[ancestorAt(p,i,k)]<d[i] by \
     arithmetic end";
    "theorem rename[n:Nat](p:Array[Nat,n],q:Array[Nat,n],f:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies all(q<n) \
     implies all(f<n) implies (forall j in iota(n). q[f[j]]==f[p[j]]) implies i<n implies \
     f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k) proof assume all(p<n) assume all(q<n) assume \
     all(f<n) assume forall j in iota(n). q[f[j]]==f[p[j]] assume i<n show \
     f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k) by arithmetic end";
    "theorem compose[n:Nat](p:Array[Nat,n],i:Nat,a:Nat,b:Nat):all(p<n) implies i<n implies \
     ancestorAt(p,ancestorAt(p,i,a),b)==ancestorAt(p,i,a+b) proof assume all(p<n) assume i<n show \
     ancestorAt(p,ancestorAt(p,i,a),b)==ancestorAt(p,i,a+b) by arithmetic end";
    "theorem range[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies i<n implies ancestorAt(p,i,k)<n \
     proof assume all(p<n) assume i<n show ancestorAt(p,i,k)<n by arithmetic end";
    "theorem self[n:Nat](p:Array[Nat,n],i:Nat):all(p<n) implies i<n implies ancestor(p,i,i) proof assume \
     all(p<n) assume i<n show ancestor(p,i,i) by arithmetic end";
    "theorem reached[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies i<n implies \
     ancestor(p,i,ancestorAt(p,i,k)) proof assume all(p<n) assume i<n show \
     ancestor(p,i,ancestorAt(p,i,k)) by arithmetic end";
    "theorem saturated[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies (forall j in \
     iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k>=n implies \
     p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) proof assume all(p<n) assume forall j in iota(n). \
     p[j]==j or d[p[j]]<d[j] assume i<n assume k>=n show p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) \
     by arithmetic end";
    "theorem lastEdge[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies (forall j in iota(n). \
     p[j]==j or d[p[j]]<d[j]) implies i<n implies k+1>=n implies \
     ancestorAt(p,i,k+1)==ancestorAt(p,i,k) proof assume all(p<n) assume forall j in iota(n). \
     p[j]==j or d[p[j]]<d[j] assume i<n assume k+1>=n show ancestorAt(p,i,k+1)==ancestorAt(p,i,k) \
     by arithmetic end";
  ]

let bad =
  [
    "theorem rootDescent[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies (forall j in \
     iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k>0 implies d[ancestorAt(p,i,k)]<d[i] \
     proof assume all(p<n) assume forall j in iota(n). p[j]==j or d[p[j]]<d[j] assume i<n assume \
     k>0 show d[ancestorAt(p,i,k)]<d[i] by arithmetic end";
    "theorem wrongGraph[n:Nat](p:Array[Nat,n],q:Array[Nat,n],f:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies all(q<n) \
     implies all(f<n) implies (forall j in iota(n). q[f[j]]==p[f[j]]) implies i<n implies \
     f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k) proof assume all(p<n) assume all(q<n) assume \
     all(f<n) assume forall j in iota(n). q[f[j]]==p[f[j]] assume i<n show \
     f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k) by arithmetic end";
    "theorem noGraph[n:Nat](p:Array[Nat,n],q:Array[Nat,n],f:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies all(q<n) \
     implies all(f<n) implies i<n implies f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k) proof assume \
     all(p<n) assume all(q<n) assume all(f<n) assume i<n show \
     f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k) by arithmetic end";
    "theorem noBound[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):i<n implies ancestorAt(p,i,k)<n proof assume i<n \
     show ancestorAt(p,i,k)<n by arithmetic end";
    "theorem cycle[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies i<n implies k>=n implies \
     p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) proof assume all(p<n) assume i<n assume k>=n show \
     p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) by arithmetic end";
    "theorem short[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies (forall j in iota(n). \
     p[j]==j or d[p[j]]<d[j]) implies i<n implies k+2>=n implies \
     p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) proof assume all(p<n) assume forall j in iota(n). \
     p[j]==j or d[p[j]]<d[j] assume i<n assume k+2>=n show p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) \
     by arithmetic end";
    "theorem nonstrict[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies (forall j in \
     iota(n). p[j]==j or d[p[j]]<=d[j]) implies i<n implies k>=n implies \
     p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) proof assume all(p<n) assume forall j in iota(n). \
     p[j]==j or d[p[j]]<=d[j] assume i<n assume k>=n show p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) \
     by arithmetic end";
    "theorem wrongDepth[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies (forall j in \
     iota(n). p[j]==j or d[j]<d[j]+1) implies i<n implies k>=n implies \
     p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) proof assume all(p<n) assume forall j in iota(n). \
     p[j]==j or d[j]<d[j]+1 assume i<n assume k>=n show p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) by \
     arithmetic end";
    "theorem unrelated[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies (forall j in \
     iota(n). p[j]==j or d[p[j]]<d[j]) implies i<n implies k>=n implies ancestorAt(p,i,k)==i proof \
     assume all(p<n) assume forall j in iota(n). p[j]==j or d[p[j]]<d[j] assume i<n assume k>=n \
     show ancestorAt(p,i,k)==i by arithmetic end";
    "theorem invalid():ancestorAt([0,2],0,0)==0 proof show ancestorAt([0,2],0,0)==0 by reflexivity \
     end";
    "theorem empty():ancestorAt(iota(0),0,0)==0 proof show ancestorAt(iota(0),0,0)==0 by \
     reflexivity end";
    "theorem wrongStep[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies i<n implies \
     ancestorAt(p,i,k+1)==ancestorAt(p,i,k) proof assume all(p<n) assume i<n show \
     ancestorAt(p,i,k+1)==ancestorAt(p,i,k) by arithmetic end";
    "fun wrong[n:Nat](p:Array[Nat,n],d:Array[Nat,n]) => (r:Array[Nat,n]) requires all(p<n) requires forall j in \
     iota(n). p[j]==j or d[p[j]]<d[j] ensures p[r]==r do return iota(n) end";
    "theorem nonuniform[n:Nat](p:Array[Nat,n],q:Array[Nat,n],i:Nat):all(p<n) implies all(q<n) implies (forall \
     j in iota(n). q[j]==ancestorAt(p,j,j)) implies i<n implies q[q[i]]==ancestorAt(p,i,i+i) proof \
     assume all(p<n) assume all(q<n) assume forall j in iota(n). q[j]==ancestorAt(p,j,j) assume \
     i<n show q[q[i]]==ancestorAt(p,i,i+i) by arithmetic end";
  ]

let () =
  List.iteri
    (fun index source ->
      let program = checked source in
      let report = Prove.run program in
      List.iter
        (fun (subject, lemma) ->
          if List.exists (fun (e : Prove.evidence) -> e.subject = subject) report.goals then
            ensure
              (List.exists
                 (fun (e : Prove.evidence) ->
                   e.subject = subject && List.mem ("theorem:" ^ lemma) e.dependencies)
                 report.goals)
              ("missing checked library dependency " ^ lemma))
        [
          ("descent", "strictlyBelow");
          ("rename", "renameSteps");
          ("compose", "composeSteps");
          ("range", "stepRange");
        ];
      ensure (Prove.success report)
        (Printf.sprintf "parent vector positive %d: %s" index
           (Yojson.Basic.to_string (Prove.json program report))))
    good;
  List.iteri
    (fun index source ->
      ensure
        (not (Prove.success (Prove.run (checked source))))
        (Printf.sprintf "proved invalid parent vector %d" index))
    bad;
  let source = read "../examples/forest.l" in
  let forest = checked source in
  let report = Prove.run forest in
  ensure (Prove.success report) "forest example proof";
  let record = Prove.json forest report in
  ensure (Prove.replay forest record) "forest replay";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         List.mem "trusted parent vector model and finite forest rules" e.dependencies)
       report.goals)
    "forest dependency absent";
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
  let forest = Prove.admit forest in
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
      "fun at[n:Nat](p:Array[Nat,n],i:Nat,k:Nat) => (r:Nat) do return ancestorAt(p,i,k) end fun \
       reachable[n:Nat](p:Array[Nat,n],i:Nat,j:Nat) => (r:Bool) do return ancestor(p,i,j) end"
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
  List.iter
    (fun (source, expected) ->
      let program = checked source |> Prove.admit in
      ensure (interpreted program = expected) "ancestry boundary interpreter";
      ensure (native program = expected) "ancestry boundary sanitized native")
    [
      ("fun main() => (r:Nat) do return ancestorAt([0,0,1],2,2) end", Ok "0");
      ("fun main() => (r:Nat) do return ancestorAt([1,0],0,5) end", Ok "1");
      ("fun main() => (r:Bool) do return ancestor([0,0,1,3],2,0) end", Ok "true");
      ("fun main() => (r:Bool) do return ancestor([0,0,1,3],2,3) end", Ok "false");
      ("fun main() => (r:Bool) do return ancestor([1,0],0,1) end", Ok "true");
      ("fun main() => (r:Bool) do return ancestor([1,0,2],0,2) end", Ok "false");
      ("fun main() => (r:Nat) do return ancestorAt([0,0,1],2,1) end", Ok "1");
      ("fun main() => (r:Bool) do return ancestor([0],0,0) end", Ok "true");
      ("fun main() => (r:Nat) do return ancestorAt([0,2],0,0) end", Error "BoundsError");
      ("fun main() => (r:Bool) do return ancestor([0,2],0,0) end", Error "BoundsError");
      ( "fun main() => (r:Nat) do let p:Array[Nat,0]=[] return ancestorAt(p,0,0) end",
        Error "BoundsError" );
      ("fun main() => (r:Bool) do return ancestor([0],0,1) end", Error "BoundsError");
      ( "fun ancestorAt(p:Array[Nat,1],i:Nat,k:Nat) => (r:Nat) do return 19 end fun main() \
         => (r:Nat) ensures r==19 do return ancestorAt([0],0,7) end",
        Ok "19" );
    ];
  let limited =
    checked "fun main() => (r:Nat) do return ancestorAt([0],0,9223372036854775807) end"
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
          ensure
            (try
               ignore (Prove.admit program);
               false
             with Diagnostic.Error _ -> true)
            "invalid forest certificate admitted";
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
          "fun validate[n:Nat](p:Array[Nat,n],d:Array[Nat,n]) requires all(p<n) requires forall j in iota(n). \
           p[j]==j or d[p[j]]<d[j] do return () end fun main() do validate([1,0],[0,0]) end";
          "fun validate[n:Nat](p:Array[Nat,n],d:Array[Nat,n]) requires all(p<n) requires forall j in iota(n). \
           p[j]==j or d[p[j]]<d[j] do return () end fun main() do validate([0,2],[0,1]) end";
          "fun validate[n:Nat](p:Array[Nat,n],d:Array[Nat,n]) requires all(p<n) requires forall j in iota(n). \
           p[j]==j or d[p[j]]<d[j] do return () end fun main() do validate([0,0],[1,0]) end";
        ]);
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "parent.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module P export theorem reached[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):all(p<n) implies i<n \
             implies ancestor(p,i,ancestorAt(p,i,k)) proof assume all(p<n) assume i<n show \
             ancestor(p,i,ancestorAt(p,i,k)) by arithmetic end";
          write application
            "import \"parent.l\" as P fun main() => (r:Nat) do have \
             ancestor([0,0],1,ancestorAt([0,0],1,7)) by P::reached([0,0],1,7) return 19 end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          let report = Prove.run program in
          ensure (Prove.success report)
            ("exported ancestry theorem: " ^ Yojson.Basic.to_string (Prove.json program report));
          ensure (native (Prove.admit program) = Ok "19") "erased imported ancestry proof";
          let status, _, _ = execute "../bin/main.exe" [ "prove"; application ] in
          ensure (status = Unix.WEXITED 0) "ancestry CLI prove"));
  Printf.printf "%d parent-vector, ancestry, forest, replay, and native checks passed\n" !checks
