open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"rank-proofs.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-rank-proofs-" suffix in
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
    "fun shifted[m:Nat,n:Nat](xs:Array[Integer,m,n]) => (r:Array[Integer,m,n])ensures r==xs+3 do return \
     rank(fun(x:Integer)=>x+3,0)(xs)end";
    "fun rowSizes[m:Nat,n:Nat](xs:Array[Integer,m,n]) => (r:Array[Nat,m])ensures \
     r==tabulate([m],fun(i:Nat)=>n)do return rank(size,1)(xs)end";
    "fun minimumRows[m:Nat,n:Nat](xs:Array[Integer,m,n]) => (r:Array[Integer,m])requires n>0 ensures forall \
     i in iota(m).r[i]==minimum(tabulate([n],fun(j:Nat)=>xs[i,j]))do return rank(minimum,1)(xs)end";
    "fun cube[a:Nat,b:Nat,c:Nat](xs:Array[Integer,a,b,c]) => (r:Array[Integer,a,b])ensures forall i in \
     iota(a).forall j in iota(b).r[i,j]==sum(tabulate([c],fun(k:Nat)=>xs[i,j,k]))do return \
     rank(sum,1)(xs)end";
    "fun whole[n:Nat](xs:Array[Integer,n]) => (r:Integer)ensures r==sum(xs)do return rank(sum,1)(xs)end";
    "fun empty(xs:Array[Integer,0,0])ensures size(rank(minimum,1)(xs))==0 do end";
    "fun empty(xs:Array[Integer,2,0]) => (r:Array[Integer,2])ensures forall i in iota(2).r[i]==0 do return \
     rank(sum,1)(xs)end";
    "fun constant[n:Nat](xs:Array[I64,n]) => (r:Array[I64,n])ensures r==tabulate([n],fun(i:Nat)=>7)do return \
     rank(fun(x:I64)=>7,0)(xs)end";
    "fun zero(xs:Array[Integer]) => (r:Integer)ensures r==xs[()]+3 do return \
     rank(fun(x:Integer)=>x+3,0)(xs)end";
    "fun matched[m:Nat,n:Nat](xs:Array[Integer,m,n])requires n==2 ensures \
     size(rank(fun(x:Array[Integer,2])=>sum(x),1)(xs))==m do end";
    "fun positive[n:Nat](xs:Array[Integer,n]) => (r:Array[Bool,n])ensures r==(xs>0)do return \
     rank(fun(x:Integer)=>x>0,0)(xs)end";
  ]

let bad =
  [
    "fun wrong[m:Nat,n:Nat](xs:Array[Integer,m,n]) => (r:Array[Integer,m])ensures forall i in \
     iota(m).r[i]==sum(tabulate([n],fun(j:Nat)=>xs[i,j]))+1 do return rank(sum,1)(xs)end";
    "fun minimumRows[m:Nat,n:Nat](xs:Array[Integer,m,n])ensures size(rank(minimum,1)(xs))==m do end";
    "fun zeroCell(xs:Array[Integer,1,0])ensures rank(minimum,1)(xs)==rank(minimum,1)(xs)do end";
    "fun overflow[m:Nat,n:Nat](xs:Array[I64,m,n])ensures rank(sum,1)(xs)==rank(sum,1)(xs)do end";
    "fun scalarOverflow[n:Nat](xs:Array[I64,n])ensures rank(fun(x:I64)=>(x+1)-1,0)(xs)==xs do end";
    "fun storedOverflow[n:Nat](xs:Array[I64,n])do let f=rank(fun(x:I64)=>(x+1)-1,0) have f(xs)==xs by \
     arithmetic end";
    "fun shape[m:Nat,n:Nat](xs:Array[Integer,m,n])ensures size(rank(fun(x:Array[Integer,2])=>sum(x),1)(xs))==m \
     do end";
  ]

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
  ensure
    (try
       ignore
         (Elaborate.parse_and_check ~file:"rank-shape-rejection.l"
            "fun shape(xs:Array[Integer,0,3])ensures size(rank(fun(x:Array[Integer,2])=>sum(x),1)(xs))==0 do end");
       false
     with Diagnostic.Error _ -> true)
    "constant empty-frame cell mismatch rejected";
  let rows = checked (read "../examples/row_totals.l") in
  let report = Prove.run rows in
  ensure (Prove.success report) "row totals full contract";
  ensure
    (List.exists
       (fun (e : Prove.evidence) -> List.mem "trusted rank cell rules" e.dependencies)
       report.goals)
    "rank dependency";
  let record = Prove.json rows report in
  ensure (Prove.replay rows record) "rank proof replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-44" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay rows stale)) "old rank report replayed";
  let imported = L_language.Modules.load ~file:"../examples/rank_proofs.l" |> Elaborate.check in
  let imported_report = Prove.run imported in
  ensure (Prove.success imported_report) "imported row theorem";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "rows"
         && List.mem "theorem:RankLaws::rowSums" e.dependencies
         && List.mem "trusted rank cell rules" e.dependencies)
       imported_report.goals)
    "rank transitive dependency";
  ensure (Prove.replay imported (Prove.json imported imported_report)) "imported rank replay";
  let rows = Prove.admit rows in
  let native = checked (read "../examples/row_totals_i64.l") |> Prove.admit in
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true native ~entry:"main";
      let status, result, errors = execute output [] in
      ensure (status = Unix.WEXITED 0 && result = "[5,0]" && errors = "") "row totals native");
  for m = 0 to 5 do
    for n = 0 to 5 do
      let input = Array.init (m * n) (fun index -> (((index * 7) + 3) mod 17) - 8) in
      let expected =
        Array.init m (fun row ->
            let sum = ref 0 in
            for column = 0 to n - 1 do
              sum := !sum + input.((row * n) + column)
            done;
            Interpret.Num (Syntax.Integer, Z.of_int !sum))
      in
      let matrix =
        Interpret.Matrix
          ([ m; n ], Array.map (fun value -> Interpret.Num (Syntax.Integer, Z.of_int value)) input)
      in
      ensure
        (Interpret.run rows ~entry:"rowTotals" [ matrix ] = Ok (Interpret.Vector expected))
        "independent row-coordinate model"
    done
  done;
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
        "rank interpreter boundary";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (matches
               (if status = Unix.WEXITED 0 && errors = "" then Ok result
                else if status = Unix.WEXITED 2 && result = "" then Error errors
                else Error ("unexpected exit: " ^ errors)))
            "rank native boundary"))
    [
      ( "fun main() => (r:Array[I64,0])do let x:Array[I64,0,0]=reshape([0,0],[])return rank(minimum,1)(x)end",
        Ok "[]" );
      ( "fun main() => (r:Array[I64,2])do let x:Array[I64,2,0]=reshape([2,0],[])return rank(sum,1)(x)end",
        Ok "[0,0]" );
      ( "fun main() => (r:Array[I64,1])do let x:Array[I64,1,0]=reshape([1,0],[])return rank(minimum,1)(x)end",
        Error "DomainError" );
      ( "fun main() => (r:Array[I64,1])do return rank(fun(x:I64)=>(x+1)-1,0)([9223372036854775807])end",
        Error "Overflow" );
      ( "fun main() => (r:Array[I64,1])do return \
         rank(sum,1)(reshape([1,3],[-1,1,9223372036854775807]))end",
        Error "Overflow" );
      ( "fun main() => (r:Array[I64,1])do return \
         rank(sum,1)(reshape([1,3],[9223372036854775807,1,-1]))end",
        Ok "[9223372036854775807]" );
    ];
  with_file ".l" (fun source ->
      let channel = open_out_bin source in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fun main()do have \
             rank(fun(x:I64)=>(x+1)-1,0)([9223372036854775807])==[9223372036854775807]by arithmetic \
             end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "rank domain admitted by CLI")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d rank cell, frame, row model, domain, and replay checks passed\n" !checks
