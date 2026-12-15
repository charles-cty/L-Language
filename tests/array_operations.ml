open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let cases =
  [
    ( "fun main() => (r:Array[Nat,0,4611686018427387904]) do return \
       tabulate([0,4611686018427387904],fun(i:(Nat,Nat))=>i.0) end",
      Error "ResourceExhausted: size is not representable",
      100 );
    ( "fun main() => (r:Array[I64,0,4611686018427387904]) do return \
       reshape([0,4611686018427387904],[]) end",
      Error "ResourceExhausted: size is not representable",
      100 );
    ( "fun main() => (r:Array[Nat,4]) do return tabulate([4],fun(i:Nat)=>i*2+1) end",
      Ok "[1,3,5,7]",
      100 );
    ( "fun main() => (r:Array[Nat,2,3]) do return tabulate([2,3],fun(i:(Nat,Nat))=>i.0*10+i.1) end",
      Ok "reshape([2,3],[0,1,2,10,11,12])",
      100 );
    ( "fun main() => (r:Array[I64,0,3]) do return tabulate([0,3],fun(i:(Nat,Nat))=>1/0) end",
      Ok "reshape([0,3],[])",
      100 );
    ( "fun main() => (r:Array[Bool]) do return tabulate([],fun(i:())=>true) end",
      Ok "reshape([],[true])",
      100 );
    ( "fun main() => (r:Array[Bool]) do return tabulate([],fun(i:())=>(1/0==0)) end",
      Error "DivisionByZero",
      100 );
    ( "fun main() => (r:Array[Nat,2,1,2]) do let offset:Nat=7 return \
       tabulate([2,1,2],fun(i:(Nat,Nat,Nat))=>i.0*10+i.2+offset) end",
      Ok "reshape([2,1,2],[7,8,17,18])",
      100 );
    ( "fun main() => (r:Array[I64,2]) do let x=[3,7] return tabulate([2],fun(i:Nat)=>x[i]) end",
      Ok "[3,7]",
      100 );
    ( "fun main() => (r:Array[I64,3]) do let x=[3,7] return tabulate([3],fun(i:Nat)=>x[i]) end",
      Error "BoundsError",
      100 );
    ( "fun main() => (r:Array[Nat,2]) do return tabulate([2],fun(i:Nat)=>i-1) end",
      Error "DomainError: negative Nat",
      100 );
    ( "fun main() => (r:Array[Nat,0,4611686018427387903,4611686018427387903]) do return \
       tabulate([0,4611686018427387903,4611686018427387903],fun(i:(Nat,Nat,Nat))=>i.0) end",
      Ok "reshape([0,4611686018427387903,4611686018427387903],[])",
      100 );
    ( "fun main() => (r:Array[Nat,4611686018427387903,4611686018427387903]) do return \
       tabulate([4611686018427387903,4611686018427387903],fun(i:(Nat,Nat))=>i.0) end",
      Error "ResourceExhausted",
      100 );
    ( "fun main() => (r:Array[Nat,2,2]) do return tabulate([2,2],fun(i:(Nat,Nat))=>i.0+i.1) end",
      Error "ResourceExhausted",
      13 );
    ( "fun main() => (r:Array[Nat,2,2]) do return tabulate([2,2],fun(i:(Nat,Nat))=>i.0+i.1) end",
      Ok "reshape([2,2],[0,1,1,2])",
      14 );
    ("fun main() => (r:Array[I64,3]) do return update([3,7,11],1,5) end", Ok "[3,5,11]", 100);
    ( "fun main() => (r:Array[I64,2,2]) do return update(reshape([2,2],[3,7,11,13]),(1,0),5) end",
      Ok "reshape([2,2],[3,7,5,13])",
      100 );
    ( "fun main() => (r:Array[I64]) do return update(reshape([],[3]),(),7) end",
      Ok "reshape([],[7])",
      100 );
    ("fun main() => (r:Array[I64,0]) do return update([],0,7) end", Error "BoundsError", 100);
    ( "fun main() => (r:Array[I64,2,2]) do return update(reshape([2,2],[3,7,11,13]),(0,2),5) end",
      Error "BoundsError",
      100 );
    ("fun main() => (r:Array[I64,3]) do return scatter([3,7,11],[2,0],[13,5]) end", Ok "[5,7,13]", 100);
    ( "fun main() => (r:Array[I64,3]) do let original=[3,7,11] let changed=scatter(original,[0],[5]) \
       return original end",
      Ok "[3,7,11]",
      100 );
    ("fun main() => (r:Array[I64,0]) do return scatter([],[],[]) end", Ok "[]", 100);
    ( "fun main() => (r:Array[I64,3]) do return scatter([3,7,11],[1,1],[5,9]) end",
      Error "DomainError: duplicate scatter index",
      100 );
    ( "fun main() => (r:Array[I64,3]) do return scatter([3,7,11],[1,1,3],[5,9,10]) end",
      Error "BoundsError",
      100 );
    ( "fun main() => (r:Array[I64,3]) do let values=compress([true,false],[5,9]) return \
       scatter([3,7,11],[0,2],values) end",
      Error "ShapeMismatch",
      100 );
    ( "fun main() => (r:Array[I64,3]) do return scatter([3,7,11],[1,1],[5,9]) end",
      Error "DomainError: duplicate scatter index",
      7 );
    ( "fun main() => (r:Array[I64,3]) do return scatter([3,7,11],[0,2],[5,9]) end",
      Error "ResourceExhausted",
      9 );
    ("fun main() => (r:Array[I64,3]) do return scatter([3,7,11],[0,2],[5,9]) end", Ok "[5,7,9]", 10);
    ("fun main() => (r:I64) do return select(true,3,7) end", Ok "3", 100);
    ( "fun main() => (r:Array[I64,3]) do return select([true,false,true],[3,7,11],0) end",
      Ok "[3,0,11]",
      100 );
    ( "fun main() => (r:Array[I64,2,2]) do let x=reshape([2,2],[3,7,11,13]) return select(false,0,x) \
       end",
      Ok "reshape([2,2],[3,7,11,13])",
      100 );
    ("fun main() => (r:Array[I64,0]) do return select(true,[],[]) end", Ok "[]", 100);
    ( "fun main() => (r:Array[I64]) do return select(false,3,reshape([],[7])) end",
      Ok "reshape([],[7])",
      100 );
    ("fun main() => (r:I64) do return select(true,3,1/0) end", Error "DivisionByZero", 100);
    ("fun main() => (r:I64) do return select(false,1/0,3) end", Error "DivisionByZero", 100);
    ( "fun main() => (r:Array[I64,2]) do let n:Nat=2 let m:Nat=1 let mask:Array[Bool,n]=[true,false] let \
       values:Array[I64,m]=[3] return select(mask,values,0) end",
      Error "ShapeMismatch",
      100 );
    ("fun main() => (r:Nat) do return rankOf(reshape([],[3])) end", Ok "0", 100);
    ( "fun main() => (r:Nat) do let x:Array[I64,0,3]=reshape([0,3],[]) return rankOf(x) end",
      Ok "2",
      100 );
  ]

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-array-operation-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let native admitted limits =
  with_file "" (fun executable ->
      with_file ".stdout" (fun output ->
          with_file ".stderr" (fun errors ->
              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true
                ~limits admitted ~entry:"main";
              let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let status =
                Fun.protect
                  ~finally:(fun () ->
                    Unix.close stdout;
                    Unix.close stderr)
                  (fun () ->
                    let pid =
                      Unix.create_process executable [| executable |] Unix.stdin stdout stderr
                    in
                    snd (Unix.waitpid [] pid))
              in
              match status with
              | Unix.WEXITED 0 when read errors = "" -> Ok (String.trim (read output))
              | Unix.WEXITED 2 when read output = "" -> Error (String.trim (read errors))
              | _ -> failwith ("native array operation failure: " ^ read errors))))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let () =
  List.iteri
    (fun index (text, expected, elements) ->
      let program =
        try Elaborate.parse_and_check ~file:"array-operation.l" text
        with Diagnostic.Error (at, message) ->
          failwith
            (Printf.sprintf "array operation case %d: %s" index (Diagnostic.render (at, message)))
      in
      let admitted = Prove.admit program in
      let limits = { Interpret.steps = 100_000; elements } in
      let actual =
        match Interpret.run ~limits admitted ~entry:"main" [] with
        | Ok value -> Ok (Interpret.display value)
        | Error f -> Error f.message
      in
      let describe = function Ok v -> v | Error e -> e in
      ensure (matches expected actual)
        (Printf.sprintf "array operation interpreter case %d: %s" index (describe actual));
      let actual = native admitted limits in
      ensure (matches expected actual)
        (Printf.sprintf "array operation native case %d: %s" index (describe actual)))
    cases;
  List.iter
    (fun text ->
      try
        ignore (Elaborate.parse_and_check ~file:"array-operation-rejected.l" text);
        failwith "expected static rejection"
      with Diagnostic.Error _ -> incr checks)
    [
      "fun main() => (r:Array[I64,2]) do return update([3,7],[0],5) end";
      "fun main() => (r:Array[I64,2]) do return scatter([3,7],[0,1],[5]) end";
      "fun main() => (r:Array[I64,2]) do return scatter([3,7],[0],[true]) end";
      "fun main() => (r:Array[Nat,2]) do return tabulate([2],fun(i:I64)=>i) end";
      "fun main() => (r:Array[Nat,2]) do return tabulate([2],fun(i:Nat)=>[i]) end";
      "fun main() => (r:Array[Nat,2]) do var counter:Nat=1 return tabulate([2],fun(i:Nat)=>counter+i) \
       end";
      "fun main() => (r:Array[I64,2]) do return select(true,[3,7],[5]) end";
    ];
  let updates =
    Elaborate.parse_and_check ~file:"array_updates.l" (read "../examples/array_updates.l")
  in
  ensure (Prove.success (Prove.run updates)) "update length and selected-element contract";
  let identity =
    Elaborate.parse_and_check ~file:"tabulate-proof.l"
      "fun indices[n:Nat](x:Array[I64,n]) => (r:Array[Nat,n]) ensures r==tabulate([n],fun(i:Nat)=>i) do \
       return iota(n) end"
  in
  ensure (Prove.success (Prove.run identity)) "identity tabulation law";
  let wrong =
    Elaborate.parse_and_check ~file:"wrong-update.l"
      "fun replace[n:Nat](x:Array[I64,n],i:Nat,value:I64) => (r:Array[I64,n]) requires i<n ensures \
       r[i]==x[i] do return update(x,i,value) end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "an updated element kept its old value in proof";
  let bad =
    Elaborate.parse_and_check ~file:"bad-tabulate.l"
      "fun main() => (r:I64) ensures select(true,3,1/0)==3 do return 3 end"
  in
  ensure (not (Prove.success (Prove.run bad))) "select hid an eager operand domain failure";
  let frame =
    Elaborate.parse_and_check ~file:"update-frame.l"
      "fun replace[n:Nat](x:Array[I64,n],i:Nat,j:Nat,value:I64) => (r:Array[I64,n]) requires i<n requires \
       j<n requires i!=j ensures r[j]==x[j] do return update(x,i,value) end"
  in
  let frame_report = Prove.run frame in
  ensure (Prove.success frame_report) "update frame needs distinct valid indices";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         (not (String.starts_with ~prefix:"domain of" e.goal))
         && List.mem "integer bounds" e.dependencies
         && (not (List.mem "cvc5" e.dependencies))
         && List.mem "VC encoder" e.dependencies)
       frame_report.goals)
    "distinct indices did not discharge the update frame locally";
  let missing_frame =
    Elaborate.parse_and_check ~file:"update-frame-missing.l"
      "fun replace[n:Nat](x:Array[I64,n],i:Nat,j:Nat,value:I64) => (r:Array[I64,n]) requires i<n requires \
       j<n ensures r[j]==x[j] do return update(x,i,value) end"
  in
  ensure (not (Prove.success (Prove.run missing_frame))) "update frame assumed index separation";
  let out_of_range =
    Elaborate.parse_and_check ~file:"update-domain.l"
      "fun sizeLaw[n:Nat](x:Array[I64,n]) => (r:Nat) ensures size(update(x,n,3))==size(x) do return \
       size(x) end"
  in
  ensure (not (Prove.success (Prove.run out_of_range))) "update length law erased a domain failure";
  let recorded = Prove.json updates (Prove.run updates) in
  let stale =
    match recorded with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-1" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay updates stale)) "old proof rule version replayed";
  let model =
    Elaborate.parse_and_check ~file:"array-operation-model.l"
      "fun replace[n:Nat](x:Array[I64,n],i:Nat,v:I64) => (r:Array[I64,n]) do return update(x,i,v) end fun \
       scatterModel[n:Nat,k:Nat,m:Nat](x:Array[I64,n],i:Array[Nat,k],v:Array[I64,m]) => (r:Array[I64,n]) do return \
       scatter(x,i,v) end fun selectModel[a:Nat,b:Nat,c:Nat](mask:Array[Bool,a],yes:Array[I64,b],no:Array[I64,c]) \
       => (r:Array[I64,a]) do return select(mask,yes,no) end fun \
       lattice[m:Nat,n:Nat](dummy:Array[I64,m,n]) => (r:Array[Nat,m,n]) do return \
       tabulate([m,n],fun(i:(Nat,Nat))=>i.0*100+i.1) end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x415252; 2026; 12; 10 |] in
  let number scalar n = Interpret.Num (scalar, Z.of_int n) in
  let vector scalar values = Interpret.Vector (Array.of_list (List.map (number scalar) values)) in
  let check_model entry arguments expected =
    let actual =
      match Interpret.run model ~entry arguments with
      | Ok v -> Ok (Interpret.display v)
      | Error f -> Error f.message
    in
    ensure (matches expected actual) ("independent array model: " ^ entry)
  in
  for sample = 0 to 499 do
    let length = Random.State.int random 17 in
    let values = List.init length (fun _ -> Random.State.int random 61 - 30) in
    let selected =
      if length > 0 && sample mod 3 <> 0 then Random.State.int random length else length
    in
    let replacement = Random.State.int random 61 - 30 in
    let expected =
      if selected >= length then Error "BoundsError"
      else
        Ok
          (Interpret.display
             (vector Syntax.I64
                (List.mapi (fun i v -> if i = selected then replacement else v) values)))
    in
    check_model "replace"
      [ vector Syntax.I64 values; number Syntax.Nat selected; number Syntax.I64 replacement ]
      expected;
    let mode = sample mod 5 in
    let indices =
      match mode with
      | 0 -> List.init length Fun.id |> List.rev
      | 1 -> []
      | 2 when length > 0 -> [ 0; 0 ]
      | 3 -> [ length ]
      | _ -> List.init (Random.State.int random 8) (fun _ -> Random.State.int random (length + 2))
    in
    let replacements =
      List.init
        (if mode = 4 then List.length indices + 1 else List.length indices)
        (fun _ -> Random.State.int random 61 - 30)
    in
    let expected =
      if List.length indices <> List.length replacements then Error "ShapeMismatch"
      else if List.exists (fun i -> i >= length) indices then Error "BoundsError"
      else if List.length (List.sort_uniq compare indices) <> List.length indices then
        Error "DomainError: duplicate scatter index"
      else
        Ok
          (Interpret.display
             (vector Syntax.I64
                (List.mapi
                   (fun i value ->
                     match List.assoc_opt i (List.combine indices replacements) with
                     | None -> value
                     | Some v -> v)
                   values)))
    in
    check_model "scatterModel"
      [ vector Syntax.I64 values; vector Syntax.Nat indices; vector Syntax.I64 replacements ]
      expected;
    let masks = List.init length (fun _ -> Random.State.bool random) in
    let yes = values
    and no =
      List.init
        (if sample mod 3 = 0 then length + 1 else length)
        (fun _ -> Random.State.int random 61 - 30)
    in
    let expected =
      if List.length no <> length then Error "ShapeMismatch"
      else
        Ok
          (Interpret.display
             (vector Syntax.I64
                (List.map2 (fun mask (a, b) -> if mask then a else b) masks (List.combine yes no))))
    in
    check_model "selectModel"
      [
        Interpret.Vector (Array.of_list (List.map (fun b -> Interpret.Bool b) masks));
        vector Syntax.I64 yes;
        vector Syntax.I64 no;
      ]
      expected
  done;
  for rows = 0 to 5 do
    for columns = 0 to 5 do
      let argument =
        Interpret.Matrix ([ rows; columns ], Array.make (rows * columns) (number Syntax.I64 0))
      in
      let expected =
        Interpret.Matrix
          ( [ rows; columns ],
            Array.init (rows * columns) (fun i ->
                number Syntax.Nat ((i / columns * 100) + (i mod columns))) )
      in
      check_model "lattice" [ argument ] (Ok (Interpret.display expected))
    done
  done;
  Printf.printf "%d array-construction, value-update, eager-selection, and native checks passed\n"
    !checks
