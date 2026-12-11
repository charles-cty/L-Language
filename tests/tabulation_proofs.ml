open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"tabulation-proofs.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-tabulation-" suffix in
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

let value scalar n = Interpret.Num (scalar, Z.of_int n)

let independent_models () =
  let runtime =
    checked
      "fn grid[m:Nat,n:Nat](shape:Nat[m,n])returns(r:Nat[m,n])do return \
       tabulate([m,n],fn(i:(Nat,Nat))=>i.0*100+i.1)end fn \
       cube[a:Nat,b:Nat,c:Nat](shape:Nat[a,b,c])returns(r:Nat[a,b,c])do return \
       tabulate([a,b,c],fn(i:(Nat,Nat,Nat))=>i.0*100+i.1*10+i.2)end fn zero()returns(r:I64)do \
       return tabulate([],fn(i:Unit)=>7)[()]end"
    |> Prove.admit
  in
  for m = 0 to 5 do
    for n = 0 to 5 do
      let expected = ref [] in
      for row = 0 to m - 1 do
        for column = 0 to n - 1 do
          expected := ((row * 100) + column) :: !expected
        done
      done;
      ensure
        (Interpret.run runtime ~entry:"grid"
           [ Interpret.Matrix ([ m; n ], Array.make (m * n) (value Syntax.Nat 0)) ]
        = Ok
            (Interpret.Matrix
               ([ m; n ], Array.of_list (List.map (value Syntax.Nat) (List.rev !expected)))))
        "rectangular tabulation differs from independent row/column model"
    done
  done;
  for a = 0 to 3 do
    for b = 0 to 3 do
      for c = 0 to 3 do
        let expected = ref [] in
        for x = 0 to a - 1 do
          for y = 0 to b - 1 do
            for z = 0 to c - 1 do
              expected := ((x * 100) + (y * 10) + z) :: !expected
            done
          done
        done;
        ensure
          (Interpret.run runtime ~entry:"cube"
             [ Interpret.Matrix ([ a; b; c ], Array.make (a * b * c) (value Syntax.Nat 0)) ]
          = Ok
              (Interpret.Matrix
                 ([ a; b; c ], Array.of_list (List.map (value Syntax.Nat) (List.rev !expected)))))
          "three-axis tabulation differs from independent coordinate model"
      done
    done
  done;
  ensure
    (Interpret.run runtime ~entry:"zero" [] = Ok (value Syntax.I64 7))
    "rank-zero callback model"

let () =
  let program =
    L_language.Modules.load ~file:"../examples/tabulation_proofs.l" |> Elaborate.check
  in
  let report = Prove.run program in
  ensure (Prove.success report) "tabulation example proof";
  ensure
    (List.exists
       (fun (entry : Prove.evidence) ->
         List.mem "trusted fixed-rank tabulation rules" entry.dependencies)
       report.goals)
    "tabulation dependency";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "tabulation replay";
  ensure
    (List.exists
       (fun (entry : Prove.evidence) ->
         entry.subject = "shifted"
         && List.mem "theorem:TabulationLaws::shiftMatrix" entry.dependencies
         && List.mem "trusted fixed-rank tabulation rules" entry.dependencies)
       report.goals)
    "tabulation imported dependency";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-43" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "old tabulation rules replayed";
  ensure
    (match Interpret.run (Prove.admit program) ~entry:"main" [] with
    | Ok value -> Interpret.display value = "reshape([2,3],[0,1,2,100,101,102])"
    | _ -> false)
    "tabulation interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true (Prove.admit program)
        ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "reshape([2,3],[0,1,2,100,101,102])" && errors = "")
        "tabulation native");
  let good =
    [
      "fn scalar[n:Nat](xs:Integer[n])returns(r:Integer[n])ensures \
       r==tabulate([n],fn(i:Nat)=>xs[i]+3)do return tabulate([n],fn(i:Nat)=>xs[i]+3)end";
      "fn coords[m:Nat,n:Nat](xs:Integer[m,n],i:Nat,j:Nat)requires i<m requires j<n ensures \
       tabulate([m,n],fn(k:(Nat,Nat))=>k.0*100+k.1)[i,j]==i*100+j do end";
      "fn empty()ensures size(tabulate([0,3],fn(i:(Nat,Nat))=>1/0))==0 do end";
      "fn empty()ensures size(tabulate([2,0],fn(i:(Nat,Nat))=>1/0))==0 do end";
      "fn cube[a:Nat,b:Nat,c:Nat](xs:Integer[a,b,c])returns(r:Integer[a,b,c])ensures r==xs*2+3 do \
       return tabulate([a,b,c],fn(i:(Nat,Nat,Nat))=>xs[i.0,i.1,i.2]*2+3)end";
      "fn zeroInequality()ensures tabulate([],fn(i:Unit)=>3)[()]<7 do end";
      "fn boolean[m:Nat,n:Nat](xs:Integer[m,n])returns(r:Bool[m,n])ensures r==(xs>0) do return \
       tabulate([m,n],fn(i:(Nat,Nat))=>xs[i.0,i.1]>0)end";
      "fn zero()returns(r:I64[])ensures r[()]==7 do return tabulate([],fn(i:Unit)=>7)end";
      "fn selected()ensures tabulate([3],fn(i:Nat)=>i*2)[[0,2]]==[0,4]do end";
    ]
  and bad =
    [
      "fn wrong[n:Nat](xs:Integer[n])returns(r:Integer[n])ensures \
       r==tabulate([n],fn(i:Nat)=>xs[i]+4)do return tabulate([n],fn(i:Nat)=>xs[i]+3)end";
      "fn bad()ensures tabulate([3],fn(i:Nat)=>toInteger(7)/(toInteger(i)-1))[0]==-7 do end";
      "fn bad(xs:I64[2,3])ensures tabulate([3,2],fn(i:(Nat,Nat))=>xs[i.0,i.1])[0,0]==xs[0,0]do end";
      "fn bad()ensures size(tabulate([2,0],fn(i:(Nat,Nat))=>1/0))==2 do end";
      "fn bad(xs:I64[2,3])ensures size(tabulate([2,3],fn(i:(Nat,Nat))=>xs[i.0,i.1]+1))==6 do end";
      "fn bad()ensures size(tabulate([],fn(i:Unit)=>1/0))==1 do end";
      "fn bad()ensures tabulate([2,3],fn(i:(Nat,Nat))=>toInteger(7)/(toInteger(i.1)-1))[0,0]==-7 \
       do end";
      "fn bad()ensures tabulate([2,3],fn(i:(Nat,Nat))=>i.0*100+i.1)[0,3]==3 do end";
      "fn bad()ensures tabulate([2,3],fn(i:(Nat,Nat))=>i.0*100+i.1)[2,0]==200 do end";
      "fn wrong()ensures tabulate([3],fn(i:Nat)=>i*2)[[0,2]]==[0,2]do end";
    ]
  in
  List.iter (fun source -> ensure (Prove.success (Prove.run (checked source))) source) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  independent_models ();
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      let matches result =
        match (result, expected) with
        | Ok actual, Ok wanted -> actual = wanted
        | Error actual, Error prefix -> String.starts_with ~prefix actual
        | _ -> false
      in
      ensure
        (matches
           (match Interpret.run admitted ~entry:"main" [] with
           | Ok result -> Ok (Interpret.display result)
           | Error error -> Error error.message))
        "tabulation interpreter domain model";
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (matches
               (if status = Unix.WEXITED 0 && errors = "" then Ok result
                else if status = Unix.WEXITED 2 && result = "" then Error errors
                else Error ("unexpected native exit: " ^ errors)))
            "tabulation sanitized native domain model"))
    [
      ("fn main()returns(r:I64[])do return tabulate([],fn(i:Unit)=>7)end", Ok "reshape([],[7])");
      ( "fn main()returns(r:I64[2,0])do return tabulate([2,0],fn(i:(Nat,Nat))=>1/0)end",
        Ok "reshape([2,0],[])" );
      ( "fn main()returns(r:I64[0,3])do return tabulate([0,3],fn(i:(Nat,Nat))=>1/0)end",
        Ok "reshape([0,3],[])" );
      ("fn main()returns(r:I64[])do return tabulate([],fn(i:Unit)=>1/0)end", Error "DivisionByZero");
      ( "fn main()returns(r:Nat[2,3])do return tabulate([2,3],fn(i:(Nat,Nat))=>i.1-1)end",
        Error "DomainError" );
      ( "fn main()returns(r:I64[2,3])do return \
         tabulate([2,3],fn(i:(Nat,Nat))=>9223372036854775807+1)end",
        Error "Overflow" );
    ];
  with_file ".l" (fun path ->
      let channel = open_out_bin path in
      Fun.protect
        ~finally:(fun () -> close_out channel)
        (fun () ->
          output_string channel
            "fn main()do have tabulate([2],fn(i:Nat)=>toInteger(7)/(toInteger(i)-1))[0]==-7 by \
             arithmetic end");
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "tabulation CLI admission")
            [ [ "check"; path ]; [ "run"; path ]; [ "build"; path; "--development"; "-o"; output ] ]));
  Printf.printf
    "%d fixed-rank tabulation, coordinate, empty-frame, domain, replay, and native checks passed\n"
    !checks
