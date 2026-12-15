open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-scatter-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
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
          (status, read output, read errors)))

let checked text = Elaborate.parse_and_check ~file:"scatter.l" text

let interpreted ?(limits = Interpret.default_limits) program =
  match Interpret.run ~limits program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let native ?(limits = Interpret.default_limits) program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true ~limits
        program ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, output, "" -> Ok (String.trim output)
      | Unix.WEXITED 2, "", errors -> Error (String.trim errors)
      | _, output, errors -> failwith ("native scatter: " ^ output ^ errors))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok value -> value | Error failure -> failure

let cases =
  [
    ( "fun main() => (r:Array[I64,2,3]) do let indices:Array[(Nat,Nat),0,2]=reshape([0,2],[]) let \
       values:Array[I64,0,2]=reshape([0,2],[]) return \
       scatter(reshape([2,3],[1,2,3,4,5,6]),indices,values) end",
      Ok "reshape([2,3],[1,2,3,4,5,6])" );
    ( "fun \
       change[m:Nat,n:Nat,a:Nat,b:Nat,c:Nat,d:Nat](x:Array[I64,m,n],i:Array[(Nat,Nat),a,b],v:Array[I64,c,d]) \
       => (r:Array[I64,m,n]) do return scatter(x,i,v) end fun main() => (r:Array[I64,2,3]) do return \
       change(reshape([2,3],[1,2,3,4,5,6]),reshape([0,2],[]),reshape([0,3],[])) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Array[I64]) do return \
       scatter(reshape([],[3]),reshape([1,1],[()]),reshape([1,1],[7])) end",
      Ok "reshape([],[7])" );
    ( "fun main() => (r:Array[I64,2,3]) do let i:Array[(Nat,Nat),2]=tabulate([2],fun(k:Nat)=>(k,2)) \
       return scatter(reshape([2,3],[1,2,3,4,5,6]),i,[7,11]) end",
      Ok "reshape([2,3],[1,2,7,4,5,11])" );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       scatter(reshape([2,3],[3,7,11,13,17,19]),[(1,0),(0,2)],[23,29]) end",
      Ok "reshape([2,3],[3,7,29,23,17,19])" );
    ( "fun main() => (r:Array[I64]) do return scatter(reshape([],[3]),[()],[7]) end",
      Ok "reshape([],[7])" );
    ( "fun main() => (r:Array[I64]) do return scatter(reshape([],[3]),[],[]) end",
      Ok "reshape([],[3])" );
    ( "fun main() => (r:Array[I64]) do return scatter(reshape([],[3]),[(),()],[7,11]) end",
      Error "DomainError: duplicate scatter index" );
    ( "fun main() => (r:Array[I64,0,3]) do return scatter(reshape([0,3],[]),[],[]) end",
      Ok "reshape([0,3],[])" );
    ( "fun main() => (r:Array[I64,0,3]) do return scatter(reshape([0,3],[]),[(0,0)],[7]) end",
      Error "BoundsError" );
    ( "fun main() => (r:Array[I64,2,0]) do return scatter(reshape([2,0],[]),[(1,0)],[7]) end",
      Error "BoundsError" );
    ( "fun main() => (r:Array[I64,2,3]) do return scatter(reshape([2,3],[1,2,3,4,5,6]),[(0,3)],[7]) \
       end",
      Error "BoundsError" );
    ( "fun main() => (r:Array[I64,2,3]) do return scatter(reshape([2,3],[1,2,3,4,5,6]),[(2,0)],[7]) \
       end",
      Error "BoundsError" );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       scatter(reshape([2,3],[1,2,3,4,5,6]),[(1,2),(1,2)],[7,11]) end",
      Error "DomainError: duplicate scatter index" );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       scatter(reshape([2,3],[1,2,3,4,5,6]),[(1,2),(1,2),(2,0)],[7,11,13]) end",
      Error "BoundsError" );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       scatter(reshape([2,3],[1,2,3,4,5,6]),[(1,2),(1,2),(2,0)],compress([true,true,false],[7,11,13])) \
       end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Array[I64,2,3]) do let \
       indices:Array[(Nat,Nat),2,1]=reshape([2,1],[(0,2),(1,0)]) let \
       values:Array[I64,2,1]=reshape([2,1],[7,11]) return \
       scatter(reshape([2,3],[1,2,3,4,5,6]),indices,values) end",
      Ok "reshape([2,3],[1,2,7,11,5,6])" );
    ( "fun main() => (r:Array[I64,3]) do return \
       scatter([3,7,11],reshape([2,1],[0,2]),reshape([2,1],[13,17])) end",
      Ok "[13,7,17]" );
    ( "fun main() => (r:Array[I64,3]) do return scatter([3,7,11],reshape([],[1]),reshape([],[13])) end",
      Ok "[3,13,11]" );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       scatter(reshape([2,3],[1,2,3,4,5,6]),reshape([],[(1,2)]),reshape([],[7])) end",
      Ok "reshape([2,3],[1,2,3,4,5,7])" );
    ( "fun updateShape[a:Nat,b:Nat,c:Nat,d:Nat](indices:Array[(Nat,Nat),a,b],values:Array[I64,c,d]) \
       => (r:Array[I64,2,3]) do return scatter(reshape([2,3],[1,2,3,4,5,6]),indices,values) end fun \
       main() => (r:Array[I64,2,3]) do return \
       updateShape(reshape([2,1],[(0,1),(1,0)]),reshape([1,2],[7,11])) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Array[I64,2,2,2]) do return \
       scatter(reshape([2,2,2],[0,1,2,3,4,5,6,7]),[(1,0,1),(0,1,0)],[11,13]) end",
      Ok "reshape([2,2,2],[0,1,13,3,4,11,6,7])" );
    ( "record Point do x:I64,y:I64 end fun main() => (r:Array[Point,1,2]) do let \
       x:Array[Point,1,2]=reshape([1,2],[Point{x=3,y=7},Point{x=11,y=13}]) return \
       scatter(x,[(0,1)],[Point{x=17,y=19}]) end",
      Ok "reshape([1,2],[Point{x=3,y=7},Point{x=17,y=19}])" );
    ( "type Option[A] = None | Some(A) fun main() => (r:Array[Option[I64],1,2]) do let \
       x:Array[Option[I64],1,2]=reshape([1,2],[None,Some(3)]) return scatter(x,[(0,0)],[Some(7)]) \
       end",
      Ok "reshape([1,2],[Some(7),Some(3)])" );
    ( "fun main() => (r:Array[Bytes,1,2]) do let \
       x:Array[Bytes,1,2]=reshape([1,2],[iota(1),iota(2)]) return scatter(x,[(0,1)],[iota(3)]) end",
      Ok "reshape([1,2],[[0],[0,1,2]])" );
    ( "fun main() => (r:Nat) do let x:Array[Array[Nat,2],1,2]=reshape([1,2],[[3,7],[11,13]]) let \
       values:Array[Bytes,1]=[iota(1)] return size(scatter(x,[(0,0)],values)) end",
      Error "ShapeMismatch" );
    ( "fun make() => (r:Array[I64,2,3]) do region local do let x=reshape([2,3],[1,2,3,4,5,6]) return \
       scatter(x,[(1,2)],[7]) end end fun main() => (r:I64) do return make()[1,2] end",
      Ok "7" );
    ( "fun main() => (r:I64) do var x:Array[I64,2,3]=reshape([2,3],[1,2,3,4,5,6]) let saved=x region \
       local do x:=scatter(x,[(1,2)],[7]) end return saved[1,2] end",
      Ok "6" );
    ( "fun make() => (r:Array[fn(Nat) -> I64,1,2]) do region local do let x:Array[fn(Nat) -> \
       I64,1,2]=reshape([1,2],[fun(i:Nat)=>3,fun(i:Nat)=>7]) let captured=[11,13] return \
       scatter(x,[(0,1)],[fun(i:Nat)=>captured[i]]) end end fun main() => (r:I64) do return \
       make()[0,1](1) end",
      Ok "13" );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       scatter(reshape([2,3],[1/0,2,3,4,5,6]),[(2,0)],[9223372036854775807+1]) end",
      Error "DivisionByZero" );
    ( "fun main() => (r:Array[I64,2,3]) do return \
       scatter(reshape([2,3],[1,2,3,4,5,6]),[(2,0)],[1/0]) end",
      Error "DivisionByZero" );
  ]

let rejected =
  [
    "fun main() => (r:Array[I64,2,2]) do return scatter(reshape([2,2],[1,2,3,4]),[0],[7]) end";
    "fun main() => (r:Array[I64,2,2]) do return scatter(reshape([2,2],[1,2,3,4]),[(0,0,0)],[7]) end";
    "fun main() => (r:Array[I64,2]) do return scatter([3,7],[(0,0)],[11]) end";
    "fun main() => (r:Array[I64]) do return scatter(reshape([],[3]),[0],[7]) end";
    "fun main() => (r:Array[I64,2]) do return scatter([3,7],[true],[11]) end";
    "fun main() => (r:Array[I64,2]) do return scatter([3,7],[0],[true]) end";
    "fun main() => (r:Array[I64,2,2]) do return \
     scatter(reshape([2,2],[1,2,3,4]),[(0,0)],reshape([1,1],[7])) end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith (Printf.sprintf "scatter case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual = interpreted program in
      ensure (matches expected actual)
        (Printf.sprintf "scatter interpreter %d: %s" index (describe actual));
      let actual = native program in
      ensure (matches expected actual)
        (Printf.sprintf "scatter native %d: %s" index (describe actual)))
    cases;
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "scatter rejection %d" index))
    rejected;
  let budget =
    checked
      "fun main() => (r:Array[I64,2,3]) do return \
       scatter(reshape([2,3],[1,2,3,4,5,6]),[(0,1),(1,2)],[7,11]) end"
    |> Prove.admit
  in
  for elements = 24 to 29 do
    let limits = { Interpret.default_limits with elements } in
    let expected =
      if elements < 28 then Error "ResourceExhausted" else Ok "reshape([2,3],[1,7,3,4,5,11])"
    in
    ensure (matches expected (interpreted ~limits budget)) "scatter interpreter allocation boundary";
    ensure (matches expected (native ~limits budget)) "scatter native allocation boundary"
  done;
  let proof =
    checked
      "fun change[m:Nat,n:Nat](x:Array[I64,m,n],a:I64,b:I64) => (r:Array[I64,m,n]) requires m>=2 requires \
       n>=3 ensures r[1,0]==a ensures r[0,2]==b ensures r[0,0]==x[0,0] do return \
       scatter(x,[(1,0),(0,2)],[a,b]) end fun zero(x:Array[I64]) => (r:Array[I64]) ensures r[()]==7 do \
       return scatter(x,[()],[7]) end"
  in
  ensure (Prove.success (Prove.run proof)) "coordinate replacement and frame laws";
  let report = Prove.json proof (Prove.run proof) in
  ensure (Prove.replay proof report) "coordinate scatter proof replay";
  let stale =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (n, v) -> (n, if n = "rules_version" then `String "l-rules-8" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay proof stale)) "old scatter rules replayed";
  let symbolic =
    checked
      "fun change[m:Nat,n:Nat](x:Array[I64,m,n],i:Nat,j:Nat,p:Nat,q:Nat,a:I64,b:I64) => (r:Array[I64,m,n]) \
       requires i<m requires j<n requires p<m requires q<n requires i!=p ensures r[i,j]==a ensures \
       r[p,q]==b do return scatter(x,[(i,j),(p,q)],[a,b]) end fun \
       frame[m:Nat,n:Nat](x:Array[I64,m,n],i:Nat,j:Nat,p:Nat,q:Nat,value:I64) => (r:Array[I64,m,n]) \
       requires i<m requires j<n requires p<m requires q<n requires i!=p ensures r[p,q]==x[p,q] do \
       return scatter(x,[(i,j)],[value]) end"
  in
  let symbolic_report = Prove.run symbolic in
  ensure (Prove.success symbolic_report) "symbolic coordinate bounds and separation";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "frame"
         && (not (String.starts_with ~prefix:"domain of" e.goal))
         && not (List.mem "cvc5" e.dependencies))
       symbolic_report.goals)
    "explicit coordinate separation should establish the frame locally";
  let separated_domain =
    checked
      "fun check[m:Nat,n:Nat](x:Array[I64,m,n],i:Nat,j:Nat,p:Nat,q:Nat) => (r:Nat) requires i<m \
       requires j<n requires p<m requires q<n requires i!=p ensures \
       size(scatter(x,[(i,j),(p,q)],[7,11]))==size(x) do return size(x) end"
  in
  let separated_report = Prove.run separated_domain in
  ensure (Prove.success separated_report) "symbolic scatter specification domain";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         (match e.proposition with Prove.Op (`Or, _) -> true | _ -> false)
         && not (List.mem "cvc5" e.dependencies))
       separated_report.goals)
    "explicit separation should discharge the disjunction locally";
  let unsafe_index =
    checked
      "fun changed(x:Array[I64,2,3]) => (r:I64) ensures scatter(x,[(0,1)],[7])[2,0]==x[2,0] do \
       return 0 end"
  in
  ensure
    (not (Prove.success (Prove.run unsafe_index)))
    "scatter frame rule erased projection bounds";
  let wrong =
    checked
      "fun change(x:Array[I64,2,3]) => (r:Array[I64,2,3]) ensures r[1,0]==7 do return \
       scatter(x,[(0,1)],[7]) end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "coordinate axes were swapped in proof";
  let bad_bound =
    checked
      "fun main() => (r:Nat) ensures \
       size(scatter(reshape([2,3],[1,2,3,4,5,6]),[(0,3)],[7]))==6 do return 6 end"
  in
  ensure
    (not (Prove.success (Prove.run bad_bound)))
    "scatter size rule erased out-of-bounds coordinates";
  let duplicate =
    checked
      "fun main() => (r:Bool) ensures \
       shape(scatter(reshape([2,3],[1,2,3,4,5,6]),[(0,1),(0,1)],[7,11]))==[2,3] do return true end"
  in
  ensure
    (not (Prove.success (Prove.run duplicate)))
    "scatter shape rule erased duplicate coordinates";
  let bad_payload =
    checked
      "fun main() => (r:I64) ensures \
       scatter(reshape([2,3],[1,2,3,4,5,6]),[(0,1)],[1/0])[0,1]==7 do return 7 end"
  in
  ensure
    (not (Prove.success (Prove.run bad_payload)))
    "scatter changed-element rule erased replacement failure";
  let duplicate_selected =
    checked
      "fun main() => (r:I64) ensures \
       scatter(reshape([2,3],[1,2,3,4,5,6]),[(0,1),(0,1)],[7,11])[0,1]==7 do return 7 end"
  in
  ensure
    (not (Prove.success (Prove.run duplicate_selected)))
    "selected-element rule erased duplicate coordinates";
  let rankzero =
    checked
      "fun main() => (r:Nat) ensures size(scatter(reshape([],[3]),[(),()],[7,11]))==1 do \
       return 1 end"
  in
  ensure (not (Prove.success (Prove.run rankzero))) "rank-zero coordinate uniqueness was proved";
  let valid_domain =
    checked
      "fun check(x:Array[I64,2,3]) => (r:Nat) ensures size(scatter(x,[(0,1),(1,2)],[7,11]))==size(x) \
       do return size(x) end"
  in
  ensure (Prove.success (Prove.run valid_domain)) "valid constant-coordinate scatter domain";
  let model =
    checked
      "fun change[m:Nat,n:Nat,k:Nat,j:Nat](x:Array[I64,m,n],indices:Array[(Nat,Nat),k],values:Array[I64,j]) \
       => (r:Array[I64,m,n]) do return scatter(x,indices,values) end fun \
       frame[m:Nat,n:Nat,a:Nat,b:Nat,c:Nat,d:Nat](x:Array[I64,m,n],indices:Array[(Nat,Nat),a,b],values:Array[I64,c,d]) \
       => (r:Array[I64,m,n]) do return scatter(x,indices,values) end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x534341; 2026; 12; 10 |] in
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n)
  and integer n = Interpret.Num (Syntax.I64, Z.of_int n) in
  for sample = 0 to 599 do
    let rows = sample mod 5 and columns = sample / 5 mod 7 in
    let original = Array.init (rows * columns) (fun i -> (i * 3) - 17) in
    let count = sample mod 6 in
    let positions =
      List.init count (fun _ ->
          if sample mod 5 = 0 then (rows, 0)
          else if sample mod 5 = 1 then (0, columns)
          else if sample mod 5 = 2 then (0, 0)
          else (Random.State.int random (max 1 rows), Random.State.int random (max 1 columns)))
    in
    let value_count = if sample mod 7 = 0 then count + 1 else count in
    let replacements = Array.init value_count (fun _ -> Random.State.int random 101 - 50) in
    let expected =
      if count <> value_count then Error "ShapeMismatch"
      else if List.exists (fun (r, c) -> r >= rows || c >= columns) positions then
        Error "BoundsError"
      else if List.length (List.sort_uniq compare positions) <> count then
        Error "DomainError: duplicate scatter index"
      else
        let result = Array.copy original in
        List.iteri (fun i (r, c) -> result.((r * columns) + c) <- replacements.(i)) positions;
        Ok (Interpret.display (Interpret.Matrix ([ rows; columns ], Array.map integer result)))
    in
    let coordinates =
      Array.of_list (List.map (fun (r, c) -> Interpret.Tuple [ nat r; nat c ]) positions)
    in
    let input = Interpret.Matrix ([ rows; columns ], Array.map integer original) in
    let actual =
      match
        Interpret.run model ~entry:"change"
          [ input; Interpret.Vector coordinates; Interpret.Vector (Array.map integer replacements) ]
      with
      | Ok value -> Ok (Interpret.display value)
      | Error failure -> Error failure.message
    in
    ensure (matches expected actual) "independent matrix scatter model";
    let index_shape = if sample mod 2 = 0 then [ count; 1 ] else [ 1; count ] in
    let value_shape =
      if sample mod 3 = 0 || sample mod 2 <> 0 then [ 1; value_count ] else [ value_count; 1 ]
    in
    let expected = if index_shape <> value_shape then Error "ShapeMismatch" else expected in
    let actual =
      match
        Interpret.run model ~entry:"frame"
          [
            input;
            Interpret.Matrix (index_shape, coordinates);
            Interpret.Matrix (value_shape, Array.map integer replacements);
          ]
      with
      | Ok value -> Ok (Interpret.display value)
      | Error failure -> Error failure.message
    in
    ensure (matches expected actual) "independent coordinate-frame shape model"
  done;
  with_file ".l" (fun file ->
      write file
        "fun change[m:Nat,n:Nat,k:Nat](x:Array[I64,m,n],indices:Array[(Nat,Nat),k],values:Array[I64,k]) => \
         (r:Array[I64,m,n]) do return scatter(x,indices,values) end fun main() => (r:()) do return \
         () end";
      let status, output, errors =
        execute "../bin/main.exe"
          [
            "run";
            file;
            "--entry";
            "change";
            "--arg";
            "reshape([2,3],[1,2,3,4,5,6])";
            "--arg";
            "[(0,2),(1,0)]";
            "--arg";
            "[7,11]";
          ]
      in
      ensure
        (status = Unix.WEXITED 0
        && String.trim output = "reshape([2,3],[1,2,7,11,5,6])"
        && errors = "")
        ("CLI coordinate scatter: " ^ errors));
  Printf.printf
    "%d coordinate scatter, shape, ordering, lifetime, and sanitized native checks passed\n" !checks
