open L_language
open Harness

let checked = parse_and_check ~file:"forest-comparison.l"
let paths = [ "../benchmarks/forest-roots/jumps.l"; "../benchmarks/forest-roots/traversal.l" ]
let nat value = Interpret.Num (Syntax.Nat, Z.of_int value)
let vector values = Interpret.Vector (Array.map nat values)

let interface (fn : Syntax.function_decl) =
  ( fn.type_parameters,
    fn.dimensions,
    fn.effects,
    fn.instances,
    List.map (fun (name, typ) -> (name, L_language.Modules.type_key typ)) fn.parameters,
    L_language.Modules.type_key fn.result_type,
    fn.witness,
    List.map L_language.Modules.expression_key fn.requires,
    List.map L_language.Modules.expression_key fn.ensures,
    fn.operation_conditions )

let () =
  let syntax = List.map (fun path -> L_language.Modules.load ~file:path) paths in
  let interfaces =
    List.map
      (fun program ->
        interface
          (List.find
             (fun (fn : Syntax.function_decl) -> fn.name = "forestRoots")
             program.Syntax.functions))
      syntax
  in
  ensure (List.for_all (( = ) (List.hd interfaces)) interfaces) "forest interfaces differ";
  let programs = List.map Elaborate.check syntax in
  let admitted =
    List.map
      (fun program ->
        let admitted, report = Prove.Admission.verify_open program in
        let report = Lazy.force report in
        ensure (Prove.success report) "forest comparison contract";
        let record = Prove.admitted_json admitted report in
        ensure (Prove.replay program record) "forest comparison replay";
        let stale =
          match record with
          | `Assoc fields ->
              `Assoc
                (List.map
                   (fun (key, value) ->
                     (key, if key = "rules_version" then `String "l-rules-42" else value))
                   fields)
          | _ -> assert false
        in
        ensure (not (Prove.replay program stale)) "pre-tabulation report replayed";
        admitted)
      programs
  in
  List.iter
    (fun program ->
      ensure
        (Interpret.run program ~entry:"forestRoots" [ vector [||]; vector [||] ] = Ok (vector [||]))
        "empty forest")
    admitted;
  for size = 1 to 4 do
    let parents = Array.make size 0 in
    let rec enumerate index =
      if index < size then
        for parent = 0 to size - 1 do
          parents.(index) <- parent;
          enumerate (index + 1)
        done
      else
        let roots = Array.make size 0 and depths = Array.make size 0 and valid = ref true in
        for start = 0 to size - 1 do
          let visited = Array.make size false in
          let rec walk current distance =
            if parents.(current) = current then (current, distance)
            else if visited.(current) then (
              valid := false;
              (current, distance))
            else (
              visited.(current) <- true;
              walk parents.(current) (distance + 1))
          in
          let root, depth = walk start 0 in
          roots.(start) <- root;
          depths.(start) <- depth
        done;
        if !valid then
          List.iter
            (fun program ->
              ensure
                (Interpret.run program ~entry:"forestRoots" [ vector parents; vector depths ]
                = Ok (vector roots))
                "forest implementation differs from independent edge-walk model")
            admitted
    in
    enumerate 0
  done;
  List.iter2
    (fun path program ->
      ensure (Interpret.run program ~entry:"main" [] = Ok (nat 87)) "forest workload model";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true program
            ~entry:"main";
          let status, value, errors = execute output [] in
          ensure
            (status = Unix.WEXITED 0 && value = "87" && errors = "")
            "forest workload sanitized native");
      List.iter
        (fun (parent, depth, expected) ->
          with_file "" (fun output ->
              let status, _, errors =
                execute "../bin/main.exe"
                  [
                    "build";
                    path;
                    "--entry";
                    "forestRoots";
                    "--arg";
                    parent;
                    "--arg";
                    depth;
                    "--runtime";
                    "../runtime/l_runtime.h";
                    "--sanitize";
                    "-o";
                    output;
                  ]
              in
              ensure (status = Unix.WEXITED 0) ("forest native adapter: " ^ errors);
              let status, value, errors = execute output [] in
              ensure
                (status = Unix.WEXITED 0 && value = expected && errors = "")
                "native forest model"))
        [ ("[]", "[]", "[]"); ("[0]", "[0]", "[0]"); ("[2,1,1,0]", "[2,0,1,3]", "[1,1,1,1]") ];
      List.iter
        (fun (parent, depth) ->
          let status, _, _ =
            execute "../bin/main.exe"
              [ "check"; path; "--entry"; "forestRoots"; "--arg"; parent; "--arg"; depth ]
          in
          ensure (status = Unix.WEXITED 1) "invalid certificate admitted")
        [ ("[1,0]", "[0,0]"); ("[0,2]", "[0,1]"); ("[0,0]", "[0]") ])
    paths admitted;
  let good =
    [
      "fun table[n:Nat](xs:Array[Integer,n]) => (r:Array[Integer,n])ensures r==xs+3 do return \
       tabulate([n],fun(i:Nat)=>xs[i]+3)end";
      "fun bound[n:Nat](xs:Array[Integer,n],i:Nat)requires i<n ensures \
       tabulate([n],fun(j:Nat)=>xs[j]+3)[i]==xs[i]+3 do end";
      "fun empty()ensures size(tabulate([0],fun(i:Nat)=>1/0))==0 do end";
    ]
  and bad =
    [
      "fun wrong[n:Nat](xs:Array[Integer,n]) => (r:Array[Integer,n])ensures r==xs+4 do return \
       tabulate([n],fun(i:Nat)=>xs[i]+3)end";
      "fun domain()ensures tabulate([3],fun(i:Nat)=>toInteger(7)/(toInteger(i)-1))[0]==-7 do end";
      "fun domain(xs:Array[I64,2])ensures size(tabulate([2],fun(i:Nat)=>xs[i]+1))==2 do end";
      "fun domain(xs:Array[I64,1])ensures tabulate([2],fun(i:Nat)=>xs[i])[0]==xs[0]do end";
      "fun domain()ensures size(tabulate([2],fun(i:Nat)=>i-1))==2 do end";
      "fun aggregate()ensures size(tabulate([2],fun(i:Nat)=>reshape([i],[7])))==2 do end";
    ]
  in
  List.iter (fun source -> ensure (Prove.success (Prove.run (checked source))) source) good;
  let table_report = Prove.run (checked (List.hd good)) in
  ensure
    (List.exists
       (fun (entry : Prove.evidence) ->
         List.mem "trusted fixed-rank tabulation rules" entry.dependencies)
       table_report.goals)
    "tabulation proof dependency";
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  with_file ".l" (fun path ->
      write path
        "fun main()do have tabulate([2],fun(i:Nat)=>toInteger(7)/(toInteger(i)-1))[0]==-7 by \
         arithmetic end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, _ = execute "../bin/main.exe" arguments in
              ensure (status = Unix.WEXITED 1) "undefined tabulation claim admitted")
            [ [ "check"; path ]; [ "run"; path ]; [ "build"; path; "--development"; "-o"; output ] ]));
  Printf.printf
    "%d forest comparison, exhaustive model, tabulation, replay, and native checks passed\n" !checks
