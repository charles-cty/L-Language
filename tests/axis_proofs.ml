open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"axis-proofs.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-axis-proofs-" suffix in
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
    "fun inverse[a:Nat,b:Nat,c:Nat](xs:Array[I64,a,b,c]) => (r:Array[I64,a,b,c])ensures r==xs do return \
     permuteAxes([2,0,1],permuteAxes([1,2,0],xs))end";
    "fun outputShape[a:Nat,b:Nat,c:Nat](xs:Array[Integer,a,b,c])ensures \
     shape(permuteAxes([1,2,0],xs))==[b,c,a]do end";
    "fun coordinate[a:Nat,b:Nat,c:Nat](xs:Array[Integer,a,b,c],i:Nat,j:Nat,k:Nat)requires i<b requires \
     j<c requires k<a ensures permuteAxes([1,2,0],xs)[i,j,k]==xs[k,i,j]do end";
    "fun compose[a:Nat,b:Nat,c:Nat](xs:Array[Integer,a,b,c])ensures \
     permuteAxes([1,0,2],permuteAxes([1,2,0],xs))==permuteAxes([2,1,0],xs)do end";
    "fun zero(xs:Array[I64])ensures permuteAxes([],xs)==xs ensures transpose(xs)==xs do end";
    "fun vector[n:Nat](xs:Array[I64,n])ensures permuteAxes([0],xs)==xs ensures transpose(xs)==xs do end";
    "fun empty(xs:Array[I64,0,2,3]) => (r:Array[I64,2,3,0])ensures r==permuteAxes([1,2,0],xs)do return \
     permuteAxes([1,2,0],xs)end";
    "fun arithmetic[a:Nat,b:Nat,c:Nat](xs:Array[Integer,a,b,c],ys:Array[Integer,a,b,c])ensures \
     permuteAxes([1,2,0],xs+ys)==permuteAxes([1,2,0],xs)+permuteAxes([1,2,0],ys)do end";
  ]

let bad =
  [
    "fun twice[a:Nat,b:Nat,c:Nat](xs:Array[I64,a,b,c])ensures \
     permuteAxes([1,2,0],permuteAxes([1,2,0],xs))==xs do end";
    "fun wrong[a:Nat,b:Nat,c:Nat](xs:Array[Integer,a,b,c],i:Nat,j:Nat,k:Nat)requires i<a requires j<b \
     requires k<c requires a==b requires b==c ensures permuteAxes([1,2,0],xs)[i,j,k]==xs[j,k,i]do \
     end";
    "fun outside(xs:Array[I64,2,3,1])ensures permuteAxes([1,2,0],xs)[3,0,0]==xs[0,0,0]do end";
    "fun outside(xs:Array[I64,2,3,1])ensures permuteAxes([1,2,0],xs)[0,1,0]==xs[0,0,0]do end";
    "fun outside(xs:Array[I64,2,3,1])ensures permuteAxes([1,2,0],xs)[0,0,2]==xs[0,0,0]do end";
    "fun overflow(xs:Array[I64,2,3,1])ensures permuteAxes([1,2,0],xs+1)==permuteAxes([1,2,0],xs)+1 do end";
  ]

let independent_models () =
  let template =
    Syntax.parse ~file:"axis-model.l"
      "fun permute[a:Nat,b:Nat,c:Nat](xs:Array[I64,a,b,c]) => (r:Array[I64,b,c,a])do return \
       permuteAxes([1,2,0],xs)end"
  in
  let fn = List.hd template.functions in
  let rec permutations = function
    | [] -> [ [] ]
    | axis :: rest ->
        List.concat_map
          (fun order ->
            List.init
              (List.length order + 1)
              (fun position ->
                List.filteri (fun i _ -> i < position) order
                @ [ axis ]
                @ List.filteri (fun i _ -> i >= position) order))
          (permutations rest)
  in
  List.iter
    (fun axes ->
      let rec expression (term : Syntax.expr) =
        let node =
          match term.node with
          | Syntax.Vector _ ->
              Syntax.Vector
                (List.map (fun n -> Syntax.expr term.span (Syntax.Number (Z.of_int n))) axes)
          | Syntax.Call (f, args) -> Syntax.Call (expression f, List.map expression args)
          | node -> node
        in
        { term with node }
      in
      let body =
        List.map
          (fun (statement : Syntax.stmt) ->
            match statement.statement with
            | Syntax.Return term -> { statement with statement = Syntax.Return (expression term) }
            | _ -> assert false)
          fn.body
      in
      let names = [ "a"; "b"; "c" ] in
      let result_type =
        Syntax.Array
          ( Syntax.Scalar Syntax.I64,
            List.map (fun axis -> Syntax.expr fn.span (Syntax.Name (List.nth names axis))) axes )
      in
      let syntax = { template with functions = [ { fn with result_type; body } ] } in
      let program = Elaborate.check syntax |> Prove.admit in
      let inverse_template =
        Syntax.parse ~file:"axis-inverse-model.l"
          "fun inverse[a:Nat,b:Nat,c:Nat](xs:Array[I64,a,b,c]) => (r:Array[I64,a,b,c])ensures r==xs do \
           return permuteAxes([2,0,1],permuteAxes([1,2,0],xs))end"
      in
      let inverse_fn = List.hd inverse_template.functions in
      let inverse =
        List.init 3 (fun source_axis ->
            List.mapi (fun axis value -> (value, axis)) axes |> List.assoc source_axis)
      in
      let rec rewrite (term : Syntax.expr) =
        let axis_vector values =
          Syntax.expr term.span
            (Syntax.Vector
               (List.map (fun n -> Syntax.expr term.span (Syntax.Number (Z.of_int n))) values))
        in
        match term.node with
        | Syntax.Call (f, [ _; ({ node = Syntax.Call _; _ } as inner) ]) ->
            { term with node = Syntax.Call (f, [ axis_vector inverse; rewrite inner ]) }
        | Syntax.Call (f, [ _; subject ]) ->
            { term with node = Syntax.Call (f, [ axis_vector axes; subject ]) }
        | _ -> term
      in
      let body =
        List.map
          (fun (statement : Syntax.stmt) ->
            match statement.statement with
            | Syntax.Return term -> { statement with statement = Syntax.Return (rewrite term) }
            | _ -> assert false)
          inverse_fn.body
      in
      ensure
        (Prove.success
           (Prove.run
              (Elaborate.check { inverse_template with functions = [ { inverse_fn with body } ] })))
        "inverse proof differs from independent position lookup";
      for a = 0 to 3 do
        for b = 0 to 3 do
          for c = 0 to 3 do
            let shape = [| a; b; c |] in
            let output_shape = List.map (Array.get shape) axes in
            let values =
              Array.init
                (a * b * c)
                (fun index -> Interpret.Num (Syntax.I64, Z.of_int ((index * 7) - 19)))
            in
            let output = Array.make (Array.length values) Interpret.Unit in
            for x = 0 to a - 1 do
              for y = 0 to b - 1 do
                for z = 0 to c - 1 do
                  let coordinate = [| x; y; z |] in
                  let output_index =
                    List.fold_left
                      (fun offset axis -> (offset * shape.(axis)) + coordinate.(axis))
                      0 axes
                  in
                  output.(output_index) <- values.((((x * b) + y) * c) + z)
                done
              done
            done;
            ensure
              (Interpret.run program ~entry:"permute" [ Interpret.Matrix ([ a; b; c ], values) ]
              = Ok (Interpret.Matrix (output_shape, output)))
              "axis execution differs from independent source-coordinate scatter model"
          done
        done
      done)
    (permutations [ 0; 1; 2 ])

let () =
  List.iter
    (fun source ->
      let program = checked source in
      let report = Prove.run program in
      if not (Prove.success report) then
        List.iter
          (fun (e : Prove.evidence) -> if not (Prove.proved e) then Printf.eprintf "%s\n%!" e.goal)
          report.goals;
      ensure (Prove.success report) source;
      ignore (Prove.admit program))
    good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Elaborate.parse_and_check ~file:"bad-axis.l" source);
           false
         with Diagnostic.Error _ -> true)
        "invalid source permutation accepted")
    [
      "fun bad(xs:Array[I64,2,3])do permuteAxes([0,0],xs)end";
      "fun bad(xs:Array[I64,2,3])do permuteAxes([0,2],xs)end";
      "fun bad(xs:Array[I64,2,3])do permuteAxes([0],xs)end";
      "fun bad(xs:Array[I64,2,3],axis:Nat)do permuteAxes([axis,0],xs)end";
    ];
  let program = L_language.Modules.load ~file:"../examples/axis_proofs.l" |> Elaborate.check in
  let report = Prove.run program in
  ensure (Prove.success report) "axis example";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "axis replay";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "roundTrip"
         && List.mem "theorem:AxisLaws::cycleInverse" e.dependencies
         && List.mem "trusted finite axis permutation rules" e.dependencies)
       report.goals)
    "axis transitive dependency";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-47" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old axis rules replayed";
  independent_models ();
  let admitted = Prove.admit program in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "reshape([3,1,2],[3,13,7,17,11,19])"
    | _ -> false)
    "axis example interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "reshape([3,1,2],[3,13,7,17,11,19])" && errors = "")
        "axis example native");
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
        "axis interpreter boundary";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (matches
               (if status = Unix.WEXITED 0 && errors = "" then Ok result
                else if status = Unix.WEXITED 2 && result = "" then Error errors
                else Error ("unexpected exit: " ^ errors)))
            "axis native boundary"))
    [
      ("fun main() => (r:Array[I64])do return permuteAxes([],reshape([],[7]))end", Ok "reshape([],[7])");
      ( "fun main() => (r:Array[I64,3,0,2])do let xs:Array[I64,2,3,0]=reshape([2,3,0],[])return \
         permuteAxes([1,2,0],xs)end",
        Ok "reshape([3,0,2],[])" );
      ( "fun main() => (r:I64)do let xs:Array[I64,2,3,1]=reshape([2,3,1],[3,7,11,13,17,19])return \
         permuteAxes([1,2,0],xs)[3,0,0]end",
        Error "BoundsError" );
      ( "fun main() => (r:Array[I64,1,1])do return \
         permuteAxes([1,0],reshape([1,1],[9223372036854775807])+1)end",
        Error "Overflow" );
    ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fun main()do let xs:Array[I64,2,3,1]=reshape([2,3,1],[3,7,11,13,17,19])have \
             permuteAxes([1,2,0],xs)[3,0,0]==xs[0,0,0]by arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "axis domain admitted by CLI")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  Printf.printf
    "%d axis permutation, inverse, coordinate, domain, replay, and native checks passed\n" !checks
