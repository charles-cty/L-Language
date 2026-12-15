open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"multi-rank-proofs.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-multi-rank-" suffix in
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
    "fun subtract[n:Nat](a:Array[Integer,n],b:Array[Integer,n]) => (r:Array[Integer,n])ensures r==a-b do return \
     rank(sub,(0,0))(a,b)end";
    "fun shift[m:Nat,n:Nat](a:Array[Integer,m,n],b:Integer) => (r:Array[Integer,m,n])ensures r==a-b do \
     return rank(sub,(0,0))(a,b)end";
    "fun shift[m:Nat,n:Nat](a:Array[Integer,m,n],b:Integer) => (r:Array[Integer,m,n])ensures r==b-a do \
     return rank(sub,(0,0))(b,a)end";
    "fun three[n:Nat](a:Array[Integer,n],b:Array[Integer,n],c:Integer) => (r:Array[Integer,n])ensures r==a-b+c do \
     return rank(fun(x:Integer,y:Integer,z:Integer)=>x-y+z,(0,0,0))(a,b,c)end";
    "fun rowSums[m:Nat,n:Nat](a:Array[Integer,m,n],b:Array[Integer,m,n]) => (r:Array[Integer,m])ensures forall i \
     in iota(m).r[i]==sum(tabulate([n],fun(j:Nat)=>a[i,j]))-sum(tabulate([n],fun(j:Nat)=>b[i,j]))do \
     return rank(fun(x:Array[Integer,n],y:Array[Integer,n])=>sum(x)-sum(y),(1,1))(a,b)end";
    "fun entire[n:Nat](a:Array[Integer,n],b:Array[Integer,n]) => (r:Integer)ensures r==sum(a)-sum(b)do \
     return rank(fun(x:Array[Integer,n],y:Array[Integer,n])=>sum(x)-sum(y),(1,1))(a,b)end";
    "fun empty(a:Array[I64,0],b:Array[I64,0])ensures size(rank(fun(x:I64,y:I64)=>x/y,(0,0))(a,b))==0 do end";
    "fun zero(a:Array[Integer],b:Integer) => (r:Integer)ensures r==a[()]-b do return \
     rank(sub,(0,0))(a,b)end";
    "fun matching[n:Nat,k:Nat](a:Array[Integer,n],b:Array[Integer,k])requires n==k ensures \
     rank(sub,(0,0))(a,b)==a-b do end";
    "fun fixed[m:Nat,n:Nat](a:Array[Integer,m,n],b:Array[Integer,n])requires n==2 ensures \
     size(rank(fun(x:Array[Integer,2],y:Array[Integer,2])=>sum(x)-sum(y),(1,1))(a,b))==m do end";
  ]

let bad =
  [
    "fun reverse[n:Nat](a:Array[Integer,n],b:Array[Integer,n]) => (r:Array[Integer,n])ensures r==b-a do return \
     rank(sub,(0,0))(a,b)end";
    "fun mismatch[n:Nat,k:Nat](a:Array[Integer,n],b:Array[Integer,k])ensures size(rank(sub,(0,0))(a,b))==n do \
     end";
    "fun overflow[n:Nat](a:Array[I64,n],b:Array[I64,n])ensures rank(sub,(0,0))(a,b)==a-b do end";
    "fun masked[n:Nat](a:Array[I64,n],b:Array[I64,n])ensures rank(fun(x:I64,y:I64)=>(x+y)-y,(0,0))(a,b)==a do end";
    "fun division[n:Nat](a:Array[I64,n],b:Array[I64,n])ensures size(rank(fun(x:I64,y:I64)=>x/y,(0,0))(a,b))==n \
     do end";
    "fun emptyShape[m:Nat,n:Nat](a:Array[Integer,0,m],b:Array[Integer,n])ensures \
     size(rank(fun(x:Array[Integer,2],y:Array[Integer,2])=>sum(x)-sum(y),(1,1))(a,b))==0 do end";
    "fun stored[n:Nat](a:Array[I64,n],b:Array[I64,n])do let f=rank(fun(x:I64,y:I64)=>(x+y)-y,(0,0)) have \
     f(a,b)==a by arithmetic end";
  ]

let independent_models () =
  let runtime =
    checked
      "fun diff[m:Nat,n:Nat](a:Array[I64,m,n],b:Array[I64,m,n]) => (r:Array[I64,m,n])do return \
       rank(sub,(0,0))(a,b)end fun replicate[m:Nat,n:Nat](a:Array[I64,m,n],b:I64) => (r:Array[I64,m,n])do \
       return rank(sub,(0,0))(b,a)end fun \
       offset[m:Nat,n:Nat](a:Array[Integer,m,n],b:Integer) => (r:Array[Integer,m])do return \
       rank(fun(x:Array[Integer,n],y:Integer)=>sum(x)+y,(1,0))(a,b)end"
    |> Prove.admit
  in
  let number scalar n = Interpret.Num (scalar, Z.of_int n) in
  for m = 0 to 5 do
    for n = 0 to 5 do
      let left = Array.init (m * n) (fun i -> (((i * 7) + 3) mod 17) - 8)
      and right = Array.init (m * n) (fun i -> (((i * 11) + 5) mod 19) - 9) in
      let matrix scalar values = Interpret.Matrix ([ m; n ], Array.map (number scalar) values) in
      ensure
        (Interpret.run runtime ~entry:"diff" [ matrix Syntax.I64 left; matrix Syntax.I64 right ]
        = Ok (matrix Syntax.I64 (Array.mapi (fun i value -> value - right.(i)) left)))
        "paired frame differs from independent coordinate model";
      ensure
        (Interpret.run runtime ~entry:"replicate" [ matrix Syntax.I64 left; number Syntax.I64 3 ]
        = Ok (matrix Syntax.I64 (Array.map (fun value -> 3 - value) left)))
        "scalar replication differs from independent coordinate model";
      let expected =
        Array.init m (fun row ->
            let sum = ref 3 in
            for col = 0 to n - 1 do
              sum := !sum + left.((row * n) + col)
            done;
            number Syntax.Integer !sum)
      in
      ensure
        (Interpret.run runtime ~entry:"offset"
           [ matrix Syntax.Integer left; number Syntax.Integer 3 ]
        = Ok (Interpret.Vector expected))
        "mixed cell ranks differ from independent row model"
    done
  done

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
  let source = read "../examples/multi_rank_proofs.l" in
  let program =
    L_language.Modules.load_source ~file:"../examples/multi_rank_proofs.l" source |> Elaborate.check
  in
  let report = Prove.run program in
  ensure (Prove.success report) "multi-rank example";
  let admitted = Prove.admit program in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "reshape([2,3],[8,9,10,11,12,13])"
    | _ -> false)
    "multi-rank example interpreter";
  let native =
    checked
      "fun main() => (r:Array[I64,2,3])do return \
       rank(sub,(0,0))(reshape([2,3],[9,10,11,12,13,14]),1)end"
    |> Prove.admit
  in
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true native ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "reshape([2,3],[8,9,10,11,12,13])" && errors = "")
        "multi-rank native");
  let record = Prove.json program report in
  ensure (Prove.replay program record) "multi-rank replay";
  independent_models ();
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "vectorDifference"
         && List.mem "theorem:MultiRankLaws::difference" e.dependencies
         && List.mem "trusted rank cell rules" e.dependencies)
       report.goals)
    "multi-rank imported dependencies";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-45" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old rank rules replayed";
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
        "multi-rank interpreter boundary";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (matches
               (if status = Unix.WEXITED 0 && errors = "" then Ok result
                else if status = Unix.WEXITED 2 && result = "" then Error errors
                else Error ("unexpected exit: " ^ errors)))
            "multi-rank native boundary"))
    [
      ("fun main() => (r:Array[I64,0])do return rank(fun(x:I64,y:I64)=>x/y,(0,0))([],0)end", Ok "[]");
      ( "fun main() => (r:Array[I64,1])do return \
         rank(fun(x:I64,y:I64)=>(x+y)-y,(0,0))([9223372036854775807],1)end",
        Error "Overflow" );
      ("fun main() => (r:I64)do return rank(sub,(0,0))(reshape([],[7]),2)end", Ok "5");
      ( "fun main() => (r:Array[I64,2])do return rank(fun(x:I64,y:I64)=>x/y,(0,0))([7,3],[1,0])end",
        Error "DivisionByZero" );
      ( "fun mismatch[n:Nat,k:Nat](a:Array[I64,n],b:Array[I64,k]) => (r:Array[I64,n])do return \
         rank(sub,(0,0))(a,b)end fun main() => (r:Array[I64,2])do return mismatch([3,7],[1])end",
        Error "ShapeMismatch" );
    ];
  with_file ".l" (fun source ->
      let channel = open_out_bin source in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fun main()do have \
             rank(fun(x:I64,y:I64)=>(x+y)-y,(0,0))([9223372036854775807],1)==[9223372036854775807]by \
             arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "multi-rank domain admitted by CLI")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  Printf.printf "%d multi-rank frame, cell, replication, domain, and native checks passed\n" !checks
