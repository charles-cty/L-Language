open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"array-rank-proofs.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-array-rank-" suffix in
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
    "fun addRows[m:Nat,n:Nat](xs:Array[Integer,m,n],amount:Integer) => (r:Array[Integer,m,n])ensures \
     r==xs+amount do return rank(add,(1,0))(xs,amount)end";
    "fun paired[m:Nat,n:Nat](xs:Array[Integer,m,n],ys:Array[Integer,m,n]) => (r:Array[Integer,m,n])ensures \
     r==xs-ys do return rank(sub,(1,1))(xs,ys)end";
    "fun zeroCell(xs:Array[Integer,2,0]) => (r:Array[Integer,2,0])ensures r==xs do return \
     rank(fun(row:Array[Integer,0])=>row+3,1)(xs)end";
    "fun matrixCells[a:Nat,b:Nat,c:Nat](xs:Array[Integer,a,b,c]) => (r:Array[Integer,a,b,c])ensures r==xs*2 \
     do return rank(fun(cell:Array[Integer,b,c])=>cell*2,2)(xs)end";
    "fun noFrame[n:Nat](xs:Array[Integer,n]) => (r:Array[Integer,n])ensures r==xs+3 do return \
     rank(fun(row:Array[Integer,n])=>row+3,1)(xs)end";
    "fun zeroResult(xs:Array[Integer,2]) => (r:Array[Integer,2])ensures r==xs+3 do return \
     rank(fun(x:Integer)=>tabulate([],fun(u:())=>x+3),0)(xs)end";
    "fun emptyFrame(xs:Array[I64,0,2])ensures size(rank(fun(row:Array[I64,2])=>row/0,1)(xs))==0 do end";
    "fun sized[m:Nat,n:Nat](xs:Array[Integer,m,n],offset:Integer)ensures \
     shape(rank(add,(1,0))(xs,offset))==[m,n]do end";
    "fun sameShape()ensures \
     tabulate([2,0],fun(i:(Nat,Nat))=>7)==tabulate([2,0],fun(i:(Nat,Nat))=>3)do end";
    "fun nested(xs:Array[Array[Nat,2],3]) => (r:Array[Nat,3,2])ensures size(r)==6 do return \
     rank(fun(x:Array[Nat,2])=>x,0)(xs)end";
    "fun signs[m:Nat,n:Nat](xs:Array[Integer,m,n]) => (r:Array[Bool,m,n])ensures r==(xs>0)do return \
     rank(fun(row:Array[Integer,n])=>row>0,1)(xs)end";
  ]

let bad =
  [
    "fun wrong[m:Nat,n:Nat](xs:Array[Integer,m,n]) => (r:Array[Integer,m,n])ensures r==xs+4 do return \
     rank(fun(row:Array[Integer,n])=>row+3,1)(xs)end";
    "fun overflow[m:Nat,n:Nat](xs:Array[I64,m,n])ensures rank(fun(row:Array[I64,n])=>(row+1)-1,1)(xs)==xs do end";
    "fun eager(xs:Array[I64,2,0])ensures size(rank(fun(row:Array[I64,0])=>row/(1/0),1)(xs))==0 do end";
    "fun eager(xs:Array[I64,1])ensures size(rank(fun(x:I64)=>tabulate([0],fun(i:Nat)=>x)/(1/0),0)(xs))==0 \
     do end";
    "fun badCell[m:Nat,n:Nat](xs:Array[Integer,m,n])ensures \
     size(rank(fun(row:Array[Integer,2])=>row+3,1)(xs))==m*2 do end";
    "fun differentEmptyShape()ensures \
     tabulate([2,0],fun(i:(Nat,Nat))=>7)==tabulate([0,2],fun(i:(Nat,Nat))=>7)do end";
    "fun nested(xs:Array[Array[Nat,2],3]) => (r:Array[Nat,3,2])ensures size(r)==3 do return \
     rank(fun(x:Array[Nat,2])=>x,0)(xs)end";
    "fun badResult[m:Nat,n:Nat,k:Nat](xs:Array[Integer,m,n],other:Array[Integer,k],flag:Bool)ensures \
     shape(rank(fun(row:Array[Integer,n])=>if flag then row else other end,1)(xs))==[m,n]do end";
  ]

let independent_models () =
  let runtime =
    checked
      "fun shift[m:Nat,n:Nat](xs:Array[Integer,m,n],offset:Array[Integer,m]) => (r:Array[Integer,m,n])do return \
       rank(fun(row:Array[Integer,n],amount:Integer)=>row+amount,(1,0))(xs,offset)end fun \
       pair[m:Nat,n:Nat](xs:Array[Integer,m,n],ys:Array[Integer,m,n]) => (r:Array[Integer,m,n])do return \
       rank(sub,(1,1))(xs,ys)end fun \
       cells[a:Nat,b:Nat,c:Nat](xs:Array[Integer,a,b,c]) => (r:Array[Integer,a,b,c])do return \
       rank(fun(cell:Array[Integer,b,c])=>cell*2,2)(xs)end"
    |> Prove.admit
  in
  let number n = Interpret.Num (Syntax.Integer, Z.of_int n) in
  for rows = 0 to 5 do
    for columns = 0 to 5 do
      let xs = Array.init (rows * columns) (fun i -> (((7 * i) + 3) mod 17) - 8)
      and ys = Array.init (rows * columns) (fun i -> (((11 * i) + 5) mod 19) - 9) in
      let offsets = Array.init rows (fun row -> (row * 3) - 7) in
      let matrix values = Interpret.Matrix ([ rows; columns ], Array.map number values) in
      let expected = Array.init (rows * columns) (fun i -> xs.(i) + offsets.(i / columns)) in
      ensure
        (Interpret.run runtime ~entry:"shift"
           [ matrix xs; Interpret.Vector (Array.map number offsets) ]
        = Ok (matrix expected))
        "row offset differs from independent coordinate model";
      ensure
        (Interpret.run runtime ~entry:"pair" [ matrix xs; matrix ys ]
        = Ok (matrix (Array.mapi (fun i value -> value - ys.(i)) xs)))
        "paired array cells differ from independent coordinate model"
    done
  done;
  for a = 0 to 3 do
    for b = 0 to 3 do
      for c = 0 to 3 do
        let xs = Array.init (a * b * c) (fun i -> (i * 3) - 7) in
        let matrix values = Interpret.Matrix ([ a; b; c ], Array.map number values) in
        ensure
          (Interpret.run runtime ~entry:"cells" [ matrix xs ]
          = Ok (matrix (Array.map (fun x -> x * 2) xs)))
          "matrix cells differ from independent three-axis model"
      done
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
  let program =
    L_language.Modules.load ~file:"../examples/array_rank_proofs.l" |> Elaborate.check
  in
  let report = Prove.run program in
  ensure (Prove.success report) "array rank example";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "array rank replay";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "shifted"
         && List.mem "theorem:ArrayRankLaws::shiftRows" e.dependencies
         && List.mem "trusted rank cell rules" e.dependencies)
       report.goals)
    "array rank transitive dependencies";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-46" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old array rank rules replayed";
  let admitted = Prove.admit program in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "reshape([2,3],[14,16,22,19,22,27])"
    | _ -> false)
    "array rank execution";
  let native =
    checked
      "fun main() => (r:Array[I64,2,3])do return \
       rank(add,(1,0))(reshape([2,3],[1,3,9,2,5,10]),[13,17])end"
    |> Prove.admit
  in
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true native ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "reshape([2,3],[14,16,22,19,22,27])" && errors = "")
        "array rank native");
  independent_models ();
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
        "array rank interpreter boundary";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (matches
               (if status = Unix.WEXITED 0 && errors = "" then Ok result
                else if status = Unix.WEXITED 2 && result = "" then Error errors
                else Error ("unexpected exit: " ^ errors)))
            "array rank native boundary"))
    [
      ( "fun main() => (r:Array[Nat,3,2])do let xs:Array[Array[Nat,2],3]=[[1,3],[7,11],[13,17]] return \
         rank(fun(x:Array[Nat,2])=>x,0)(xs)end",
        Ok "reshape([3,2],[1,3,7,11,13,17])" );
      ( "fun main() => (r:Array[I64,2,0])do let xs:Array[I64,2,0]=reshape([2,0],[])return \
         rank(fun(row:Array[I64,0])=>row+3,1)(xs)end",
        Ok "reshape([2,0],[])" );
      ( "fun main() => (r:Array[I64,0,2])do let xs:Array[I64,0,2]=reshape([0,2],[])return \
         rank(fun(row:Array[I64,2])=>row/0,1)(xs)end",
        Ok "reshape([0,2],[])" );
      ( "fun main() => (r:Array[I64,2,0])do let xs:Array[I64,2,0]=reshape([2,0],[])return \
         rank(fun(row:Array[I64,0])=>row/(1/0),1)(xs)end",
        Error "DivisionByZero" );
      ( "fun main() => (r:Array[I64,1,1])do return \
         rank(fun(row:Array[I64,1])=>(row+1)-1,1)(reshape([1,1],[9223372036854775807]))end",
        Error "Overflow" );
      ( "fun main() => (r:Array[I64,1,0])do return \
         rank(fun(x:I64)=>tabulate([0],fun(i:Nat)=>x)/(1/0),0)([7])end",
        Error "DivisionByZero" );
    ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fun main()do let xs:Array[I64,2,0]=reshape([2,0],[])have \
             size(rank(fun(row:Array[I64,0])=>row/(1/0),1)(xs))==0 by arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "empty result hid callback failure")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  Printf.printf
    "%d array-result rank, frame/cell, shape, domain, replay, and native checks passed\n" !checks
