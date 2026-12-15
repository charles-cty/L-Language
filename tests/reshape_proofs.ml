open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"reshape-proofs.l" source

let prove source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (goal : Prove.evidence) ->
        if not (Prove.proved goal) then Printf.eprintf "%s\n%!" goal.goal)
      report.goals;
  ensure (Prove.success report) source;
  Prove.admit program

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-reshape-proofs-" suffix in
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

let good =
  [
    "fun matrix(xs:Array[Integer,6],i:Nat,j:Nat)requires i<2 requires j<3 ensures \
     reshape([2,3],xs)[i,j]==xs[i*3+j]do end";
    "fun cube(xs:Array[Integer,24],i:Nat,j:Nat,k:Nat)requires i<2 requires j<3 requires k<4 ensures \
     reshape([2,3,4],xs)[i,j,k]==xs[i*12+j*4+k]do end";
    "fun zero(xs:Array[I64,1])ensures reshape([],xs)[()]==xs[0]do end";
    "fun vector[n:Nat](xs:Array[I64,n])ensures reshape([n],xs)==xs do end";
    "fun symbolic[n:Nat](xs:Array[Integer,n],a:Nat,i:Nat,j:Nat)requires n==a*3 requires i<a requires j<3 \
     ensures reshape([a,3],xs)[i,j]==xs[i*3+j]do end";
    "fun translated(xs:Array[Integer,6])ensures reshape([2,3],xs+7)==reshape([2,3],xs)+7 do end";
    "fun cycle(xs:Array[Integer,24],i:Nat,j:Nat,k:Nat)requires i<3 requires j<4 requires k<2 ensures \
     permuteAxes([1,2,0],reshape([2,3,4],xs))[i,j,k]==xs[k*12+i*4+j]do end";
    "fun empty(xs:Array[Integer,0])ensures reshape([2,0,3],xs)==tabulate([2,0,3],fun(i:(Nat,Nat,Nat))=>0) \
     do end";
    "fun selection(xs:Array[I64,3])ensures reshape([3],xs)[[2,0]]==xs[[2,0]]do end";
  ]

let bad =
  [
    "fun wrong(xs:Array[Integer,6],i:Nat,j:Nat)requires i<2 requires j<3 ensures \
     reshape([2,3],xs)[i,j]==xs[j*2+i]do end";
    "fun wrong(xs:Array[I64,5])ensures reshape([2,3],xs)==reshape([2,3],xs)do end";
    "fun wrong(xs:Array[I64,0])ensures reshape([],xs)==reshape([],xs)do end";
    "fun wrong(xs:Array[I64,1])ensures reshape([2,0,3],xs)==reshape([2,0,3],xs)do end";
    "fun outside(xs:Array[I64,6])ensures reshape([2,3],xs)[0,3]==xs[3]do end";
    "fun outside(xs:Array[I64,6])ensures reshape([2,3],xs)[2,0]==xs[0]do end";
    "fun outside(xs:Array[I64,0])ensures reshape([2,0,3],xs)[0,0,0]==0 do end";
    "fun overflow(xs:Array[I64,6])ensures reshape([2,3],xs+1)==reshape([2,3],xs)+1 do end";
    "fun eager(xs:Array[I64,1])ensures reshape([1],xs+(1/0))==reshape([1],xs+(1/0))do end";
    "fun distinct(xs:Array[Integer,6],ys:Array[Integer,6],i:Nat,j:Nat)requires i<2 requires j<3 ensures \
     reshape([2,3],xs)[i,j]==ys[i*3+j]do end";
    "fun symbolic[n:Nat](xs:Array[Integer,n],a:Nat,i:Nat,j:Nat)requires i<a requires j<3 ensures \
     reshape([a,3],xs)[i,j]==xs[i*3+j]do end";
  ]

let coordinate_models () =
  let template =
    Syntax.parse ~file:"reshape-model.l"
      "fun observe(xs:Array[I64,24],i:Nat,j:Nat,k:Nat) => (r:I64)requires i<2 requires j<3 requires \
       k<4 ensures r==xs[0]do return reshape([2,3,4],xs)[i,j,k]end"
  in
  let fn = List.hd template.functions in
  let input =
    Interpret.Vector
      (Array.init 24 (fun position -> Interpret.Num (Syntax.I64, Z.of_int ((position * 7) - 19))))
  in
  let position = ref 0 in
  (* Enumerate coordinates in storage order, independently of the stride formula. *)
  for i = 0 to 1 do
    for j = 0 to 2 do
      for k = 0 to 3 do
        let rec replace (term : Syntax.expr) =
          let node =
            match term.node with
            | Syntax.Number _ -> Syntax.Number (Z.of_int !position)
            | Syntax.Index (array, index) -> Syntax.Index (array, replace index)
            | Syntax.Binary (op, left, right) -> Syntax.Binary (op, replace left, replace right)
            | node -> node
          in
          { term with node }
        in
        (* Pin coordinates through entry preconditions, keeping the observed source index variable. *)
        let pin name value =
          Syntax.expr fn.span
            (Syntax.Binary
               ( `Equal,
                 Syntax.expr fn.span (Syntax.Name name),
                 Syntax.expr fn.span (Syntax.Number (Z.of_int value)) ))
        in
        let syntax =
          {
            template with
            functions =
              [
                {
                  fn with
                  requires = fn.requires @ [ pin "i" i; pin "j" j; pin "k" k ];
                  ensures = List.map replace fn.ensures;
                };
              ];
          }
        in
        let pinned = Elaborate.check syntax in
        ensure (Prove.success (Prove.run pinned)) "row-major proof differs from storage enumeration";
        let arguments =
          input :: List.map (fun n -> Interpret.Num (Syntax.Nat, Z.of_int n)) [ i; j; k ]
        in
        ensure
          (Interpret.run (Prove.admit pinned) ~entry:"observe" arguments
          = Ok (Interpret.Num (Syntax.I64, Z.of_int ((!position * 7) - 19))))
          "row-major execution differs from storage enumeration";
        incr position
      done
    done
  done

let () =
  List.iter (fun source -> ignore (prove source)) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (checked source);
           false
         with Diagnostic.Error _ -> true)
        "incorrect expected permutation shape accepted")
    [
      "fun matrix(xs:Array[I64,2,3]) => (r:Array[I64,2,3])do return xs end fun main() => (r:Array[I64,2,3])do \
       return transpose(matrix(reshape([2,3],[1,2,3,4,5,6])))end";
      "fun cube(xs:Array[I64,2,3,1]) => (r:Array[I64,2,3,1])do return xs end fun \
       main() => (r:Array[I64,1,3,2])do return \
       permuteAxes([1,2,0],cube(reshape([2,3,1],[1,2,3,4,5,6])))end";
    ];
  coordinate_models ();
  let program = L_language.Modules.load ~file:"../examples/reshape_proofs.l" |> Elaborate.check in
  let report = Prove.run program in
  ensure (Prove.success report) "reshape example";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "reshape replay";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "rowOrder"
         && List.mem "theorem:ReshapeLaws::rowMajorSix" goal.dependencies
         && List.mem "trusted row-major reshape rules" goal.dependencies)
       report.goals)
    "reshape dependency missing";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-48" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old reshape rules replayed";
  let admitted = Prove.admit program in
  let expected = "reshape([3,2],[3,13,7,17,11,19])" in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = expected
    | _ -> false)
    "reshape interpreter example";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure (status = Unix.WEXITED 0 && result = expected && errors = "") "reshape native example");
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      let matches actual =
        match (actual, expected) with
        | Ok a, Ok b -> a = b
        | Error message, Error prefix -> String.starts_with ~prefix message
        | _ -> false
      in
      ensure
        (matches
           (match Interpret.run admitted ~entry:"main" [] with
           | Ok value -> Ok (Interpret.display value)
           | Error error -> Error error.message))
        "reshape interpreter boundary";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (matches
               (if status = Unix.WEXITED 0 && errors = "" then Ok result
                else if status = Unix.WEXITED 2 && result = "" then Error errors
                else Error ("unexpected exit: " ^ errors)))
            "reshape native boundary"))
    [
      ("fun main() => (r:I64)do return reshape([],[7])[()]end", Ok "7");
      ("fun main() => (r:Array[I64,2,0,3])do return reshape([2,0,3],[])end", Ok "reshape([2,0,3],[])");
      ("fun main() => (r:Array[I64,0,2,3])do return reshape([0,2,3],[])end", Ok "reshape([0,2,3],[])");
      ("fun main() => (r:Array[I64,2,3,0])do return reshape([2,3,0],[])end", Ok "reshape([2,3,0],[])");
      ( "fun cube(xs:Array[I64,2,3,1]) => (r:Array[I64,2,3,1])do return xs end fun \
         main() => (r:Array[I64,3,1,2])ensures r[2,0,1]==19 do return \
         permuteAxes([1,2,0],cube(reshape([2,3,1],[3,7,11,13,17,19])))end",
        Ok "reshape([3,1,2],[3,13,7,17,11,19])" );
      ( "fun main() => (r:Array[I64,2,3])do return reshape([2,3],[3,7,11,13,17])end",
        Error "ShapeMismatch" );
      ( "fun main() => (r:I64)do return reshape([2,3],[3,7,11,13,17,19])[0,3]end",
        Error "BoundsError" );
      ( "fun main() => (r:Array[I64,1,1])do return reshape([1,1],[9223372036854775807]+1)end",
        Error "Overflow" );
    ];
  let identity =
    prove "fun main() => (r:Array[I64,3])ensures r==[3,7,11]do return reshape([3],[3,7,11])end"
  in
  List.iter
    (fun elements ->
      let limits = { Interpret.steps = 100_000; elements } in
      let expected = if elements = 7 then Ok "[3,7,11]" else Error "ResourceExhausted" in
      let matches = function
        | Ok value -> expected = Ok value
        | Error error -> (
            match expected with Error prefix -> String.starts_with ~prefix error | _ -> false)
      in
      ensure
        (matches
           (match Interpret.run ~limits identity ~entry:"main" [] with
           | Ok value -> Ok (Interpret.display value)
           | Error error -> Error error.message))
        "identity reshape lost interpreter allocation";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true ~limits identity
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (matches
               (if status = Unix.WEXITED 0 && errors = "" then Ok result
                else if status = Unix.WEXITED 2 && result = "" then Error errors
                else Error ("unexpected exit: " ^ errors)))
            "identity reshape lost native allocation"))
    [ 6; 7 ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fun main()do have reshape([2,3],[7])==reshape([2,3],[7])by arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "undefined reshape admitted by CLI")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d reshape coordinate, domain, replay, and native checks passed\n" !checks
