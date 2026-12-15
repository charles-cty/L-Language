open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"stable-selection.l" source

let read path =
  let input = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in input)
    (fun () -> really_input_string input (in_channel_length input))

let with_file suffix action =
  let path = Temp.file "l-stable-selection-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let native admitted =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true admitted
        ~entry:"main";
      with_file ".out" (fun output ->
          let channel = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () -> Unix.close channel)
              (fun () ->
                let pid =
                  Unix.create_process executable [| executable |] Unix.stdin channel Unix.stderr
                in
                snd (Unix.waitpid [] pid))
          in
          ensure (status = Unix.WEXITED 0) "stable selection sanitized native status";
          String.trim (read output)))

let good =
  [
    "theorem selected[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat): i<n and mask[i] implies \
     concat(compress(take(i,mask),take(i,xs)),[xs[i]])==compress(take(i+1,mask),take(i+1,xs)) \
     proof assume i<n and mask[i] show \
     concat(compress(take(i,mask),take(i,xs)),[xs[i]])==compress(take(i+1,mask),take(i+1,xs)) by \
     arithmetic end";
    "theorem omitted[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat): i<n and not mask[i] implies \
     compress(take(i,mask),take(i,xs))==compress(take(i+1,mask),take(i+1,xs)) proof assume i<n and \
     not mask[i] show compress(take(i,mask),take(i,xs))==compress(take(i+1,mask),take(i+1,xs)) by \
     arithmetic end";
    "fun bound[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat) => (r:Nat) requires i<=n ensures \
     size(compress(take(i,mask),take(i,xs)))<=i do return 0 end";
    "fun finish[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat) => (r:Bool) requires i==n ensures r do \
     return compress(mask,xs)==compress(take(i,mask),take(i,xs)) end";
    "fun empty(mask:Array[Bool,0],xs:Array[I64,0]) => (r:Bool) ensures r do return compress(mask,xs)==[] end";
  ]

let bad =
  [
    "theorem wrong[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat): i<n and mask[i] implies \
     concat(compress(take(i,mask),take(i,xs)),[xs[0]])==compress(take(i+1,mask),take(i+1,xs)) \
     proof assume i<n and mask[i] show \
     concat(compress(take(i,mask),take(i,xs)),[xs[0]])==compress(take(i+1,mask),take(i+1,xs)) by \
     arithmetic end";
    "theorem wrong[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat): i<n and not mask[i] implies \
     concat(compress(take(i,mask),take(i,xs)),[xs[i]])==compress(take(i+1,mask),take(i+1,xs)) \
     proof assume i<n and not mask[i] show \
     concat(compress(take(i,mask),take(i,xs)),[xs[i]])==compress(take(i+1,mask),take(i+1,xs)) by \
     arithmetic end";
    "theorem wrong[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat): i<n and mask[i] implies \
     compress(take(i,mask),take(i,xs))==compress(take(i+1,mask),take(i+1,xs)) proof assume i<n and \
     mask[i] show compress(take(i,mask),take(i,xs))==compress(take(i+1,mask),take(i+1,xs)) by \
     arithmetic end";
    "theorem wrong[n:Nat](mask:Array[Bool,n],other:Array[Bool,n],xs:Array[I64,n],i:Nat): i<n and mask[i] implies \
     concat(compress(take(i,other),take(i,xs)),[xs[i]])==compress(take(i+1,mask),take(i+1,xs)) \
     proof assume i<n and mask[i] show \
     concat(compress(take(i,other),take(i,xs)),[xs[i]])==compress(take(i+1,mask),take(i+1,xs)) by \
     arithmetic end";
    "fun domain(mask:Array[Bool,2],xs:Array[I64,3]) => (r:Nat) ensures size(compress(mask,xs))<=3 do return \
     0 end";
    "fun domain[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat) => (r:Nat) requires i<=n ensures \
     size(compress(take(i+1,mask),take(i+1,xs)))<=i+1 do return 0 end";
    "fun missing[n:Nat](mask:Array[Bool,n],xs:Array[I64,n],i:Nat) => (r:Bool) requires i<n ensures r do \
     return compress(take(i,mask),take(i,xs))==compress(take(i+1,mask),take(i+1,xs)) end";
  ]

let () =
  let open Prove in
  let zero = N Z.zero and negative = N Z.minus_one in
  let mask = V (8000, Core.Array (Core.Scalar Syntax.Bool, [ Core.Known (Z.of_int 3) ]))
  and data = V (8001, Core.Array (Core.Scalar Syntax.I64, [ Core.Known (Z.of_int 3) ])) in
  let partial =
    Op (`Compress, [ Op (`Take, [ negative; mask ]); Op (`Take, [ negative; data ]) ])
  in
  let scoped =
    Op
      ( `Forall,
        [
          V (8002, Core.Scalar Syntax.Nat);
          Op (`Iota, [ zero ]);
          Op (`Le, [ Op (`Size, [ partial ]); negative ]);
        ] )
  in
  ensure (establish [ scoped ] (B false) = None) "vacuous quantified selection leaked a bound";
  ensure
    (establish [] (Op (`Le, [ Op (`Size, [ partial ]); negative ])) = None)
    "undefined negative prefix acquired a cardinality bound";
  List.iteri
    (fun i source ->
      ensure (Prove.success (Prove.run (checked source))) (Printf.sprintf "selection theorem %d" i))
    good;
  List.iteri
    (fun i source ->
      ensure
        (try not (Prove.success (Prove.run (checked source))) with Diagnostic.Error _ -> true)
        (Printf.sprintf "false selection theorem %d" i))
    bad;
  let program = checked (read "../examples/stable_selection.l") in
  let before = Smt.query_count () in
  let report = Prove.run program in
  ensure (Prove.success report) "stable loop exact content and length";
  ensure (Smt.query_count () > before) "measured SMT query count";
  List.iter
    (fun subject ->
      ensure
        (List.exists
           (fun (e : Prove.evidence) ->
             e.subject = subject && List.mem "theorem:selectionLength" e.dependencies)
           report.goals)
        ("bypassed selection length proof in " ^ subject))
    [ "selectLoop"; "selectArray" ];
  ensure
    (List.exists
       (fun (e : Prove.evidence) -> List.mem "trusted stable selection rules" e.dependencies)
       report.goals)
    "selection rule trust dependency";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "stable selection replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-31" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program old)) "old selection evidence";
  let wrong =
    checked
      "fun wrong(mask:Array[Bool,2],input:Array[Nat,2]) => (r:Bytes) do buffer b:Nat capacity 2 do var \
       i:Nat=0 while i<2 invariant i<=2 invariant bufferCapacity(b)==2 invariant \
       bufferValues(b)==compress(take(i,mask),take(i,input)) do if mask[i] then assert \
       tryAppend(b,[input[0]]) end i:=i+1 end have bufferValues(b)==compress(mask,input) by \
       reflexivity return bufferValues(b) end end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "wrong selected value preserved invariant";
  ensure
    (try
       ignore (Prove.admit wrong);
       false
     with Diagnostic.Error _ -> true)
    "false selection invariant admitted an erased claim";
  let admitted = Prove.admit program in
  List.iter
    (fun entry ->
      let args =
        [
          Interpret.Vector [| Interpret.Bool true |];
          Interpret.Vector
            [| Interpret.Num (Syntax.I64, Z.one); Interpret.Num (Syntax.I64, Z.zero) |];
        ]
      in
      ensure
        (match Interpret.run admitted ~entry args with
        | Error e -> e.message = "ShapeMismatch"
        | _ -> false)
        "selection variants disagree on mismatched mask shape";
      ensure
        (match
           Interpret.run
             ~limits:{ Interpret.default_limits with elements = 0 }
             admitted ~entry
             [
               Interpret.Vector [| Interpret.Bool true |];
               Interpret.Vector [| Interpret.Num (Syntax.I64, Z.one) |];
             ]
         with
        | Error e -> String.starts_with ~prefix:"ResourceExhausted" e.message
        | _ -> false)
        "selection variants must report exhausted allocation")
    [ "selectLoop"; "selectArray" ];
  ensure (native admitted = "([-7,-7,5],[-7,-7,5])") "stable selection native order and duplicates";
  let random = Random.State.make [| 0x53454c45; 0x4354494f |] in
  for n = 0 to 7 do
    for bits = 0 to (1 lsl n) - 1 do
      let mask = Array.init n (fun i -> bits land (1 lsl i) <> 0) in
      let values = Array.init n (fun _ -> Random.State.int random 81 - 40) in
      let expected =
        List.filteri (fun i _ -> mask.(i)) (Array.to_list values)
        |> List.map (fun x -> Interpret.Num (Syntax.I64, Z.of_int x))
        |> Array.of_list
      in
      let args =
        [
          Interpret.Vector (Array.map (fun x -> Interpret.Bool x) mask);
          Interpret.Vector (Array.map (fun x -> Interpret.Num (Syntax.I64, Z.of_int x)) values);
        ]
      in
      List.iter
        (fun entry ->
          ensure
            (Interpret.run admitted ~entry args = Ok (Interpret.Vector expected))
            "independent stable subsequence model")
        [ "selectLoop"; "selectArray" ]
    done
  done;
  let boundary =
    checked
      "fun main() => (r:(Array[I64,2],Array[I64,0])) do return \
       (compress([true,false,true],[-9223372036854775807-1,0,9223372036854775807]), \
       compress([false,false,false],[19,-7,23])) end"
  in
  let admitted = Prove.admit boundary in
  let expected = "([-9223372036854775808,9223372036854775807],[])" in
  ensure (native admitted = expected) "selection native extrema and empty output";
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = expected
    | _ -> false)
    "selection interpreter extrema and empty output";
  List.iter
    (fun path ->
      let program = checked (read path) in
      ensure (Prove.success (Prove.run program)) "benchmark target proof";
      let admitted = Prove.admit program in
      ensure (native admitted = "13152") "benchmark sanitized native workload";
      ensure
        (match Interpret.run admitted ~entry:"main" [] with
        | Ok value -> Interpret.display value = "13152"
        | _ -> false)
        "benchmark interpreter workload")
    [ "../benchmarks/stable-selection/loop.l"; "../benchmarks/stable-selection/array.l" ];
  Printf.printf "%d stable selection, prefix, state, model, and native checks passed\n" !checks
