open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"ordered-folds.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-ordered-folds-" suffix in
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
    "fun short()ensures foldl(fun(acc:I64,item:I64)=>if item==0 then acc else acc/item \
     end,7,[0,1])==7 do end";
    "fun captured(n:Integer)ensures \
     foldl(fun(acc:Integer,item:Integer)=>acc-item+n,toInteger(7),[toInteger(3),toInteger(11)])==2*n-7 \
     do end";
    "fun right()ensures foldr(fun(item:I64,acc:I64)=>item*2-acc,7,[3,11])==-9 do end";
    "fun empty()ensures foldl(fun(acc:I64,item:I64)=>1/0,7,[])==7 do end";
    "fun identity[n:Nat](xs:Array[Integer,n])ensures \
     foldl(sub,toInteger(7),xs)==foldl(fun(acc:Integer,item:Integer)=>acc-item,toInteger(7),xs)do \
     end";
    "fun empty()ensures foldl(sub,7,[])==7 ensures foldr(sub,7,[])==7 ensures \
     scanl(sub,7,[])==[7]do end";
    "fun direction()ensures foldl(sub,7,[3,11])==-7 ensures foldr(sub,7,[3,11])==-1 ensures \
     scanl(sub,7,[3,11])==[7,4,-7]do end";
    "fun safe()ensures foldr(add,0,[9223372036854775807,1,-1])==9223372036854775807 do end";
    "fun safe()ensures foldl(add,0,[-1,1,9223372036854775807])==9223372036854775807 do end";
    "fun scan[n:Nat](xs:Array[Integer,n],initial:Integer)ensures size(scanl(add,initial,xs))==n+1 ensures \
     scanl(add,initial,xs)[0]==initial ensures scanl(add,initial,xs)[n]==foldl(add,initial,xs)do \
     end";
    "fun prefix[n:Nat](xs:Array[Integer,n],k:Nat)requires k<=n ensures \
     scanl(sub,toInteger(7),xs)[k]==foldl(sub,toInteger(7),take(k,xs))do end";
    "fun prefixSums[n:Nat](xs:Array[Integer,n],k:Nat)requires k<n ensures sums(xs)[k]==sum(take(k+1,xs)) \
     ensures size(sums(xs))==n do end";
    "fun short[n:Nat](xs:Array[Integer,n])ensures foldl(fun(acc:Integer,item:Integer)=>if true then acc \
     else 1/0 end,toInteger(3),xs)==toInteger(3)do end";
    "fun different[n:Nat](xs:Array[Integer,n])ensures \
     foldr(fun(item:Integer,acc:Integer)=>acc,toInteger(3),xs)==toInteger(3)do end";
    "theorem fold[n:Nat](xs:Array[Integer,n]):foldl(sub,toInteger(0),xs)==-sum(xs)proof induct xs do \
     case empty do show foldl(sub,toInteger(0),xs)==-sum(xs)by arithmetic end case append do have \
     foldl(sub,toInteger(0),take(n-1,xs))==-sum(take(n-1,xs))by induction show \
     foldl(sub,toInteger(0),xs)==-sum(xs)by induction end end end";
    "fun tuple()ensures \
     foldl(fun(acc:(I64,I64),item:I64)=>(acc.0+item,acc.1+1),(0,0),[3,7])==(10,2)do end";
    "fun boolean()ensures foldl(fun(acc:Bool,item:Bool)=>acc and item,true,[true,false])==false do \
     end";
    "fun nat()ensures foldl(sub,10,[1,2])==7 ensures scanl(sub,10,[1,2])==[10,9,7]do end";
  ]

let bad =
  [
    "fun eager()ensures foldl(fun(acc:I64,item:I64)=>acc,1/0,[])==0 do end";
    "fun callback()ensures foldl(fun(acc:I64,item:I64)=>acc,0,[1/0])==0 do end";
    "fun callback()ensures foldl(fun(acc:I64,item:I64)=>(1/(item-1))*0,0,[1])==0 do end";
    "fun capture(n:Integer,m:Integer)ensures \
     foldl(fun(acc:Integer,item:Integer)=>acc+n,toInteger(0),[toInteger(1)])==foldl(fun(acc:Integer,item:Integer)=>acc+m,toInteger(0),[toInteger(1)])do \
     end";
    "fun current(xs:borrow MutSlice[Nat],seed:Nat)requires viewLength(xs)>0 requires seed==0 \
     ensures foldl(add,seed,old(values(xs)))==foldl(add,seed,values(xs))do fill(xs,7)end";
    "fun overflow()ensures foldl(add,0,[9223372036854775807,1,-1])==9223372036854775807 do end";
    "fun overflow()ensures scanl(add,0,[9223372036854775807,1,-1])[3]==9223372036854775807 do end";
    "fun overflow()ensures foldr(add,0,[-1,1,9223372036854775807])==9223372036854775807 do end";
    "fun overflow()ensures \
     foldl(fun(acc:I64,item:I64)=>(acc+item)-item,9223372036854775807,[1])==9223372036854775807 do \
     end";
    "fun wrong()ensures foldl(sub,0,[1,2])==foldr(sub,0,[1,2])do end";
    "fun wrong()ensures scanl(sub,0,[1,2])==[0,1,-1]do end";
    "fun wrong()ensures \
     foldl(fun(acc:Integer,item:Integer)=>acc/toInteger(item),toInteger(0),[toInteger(0)])==0 do \
     end";
    "fun nat(seed:Nat,xs:Array[Nat,1])requires seed==1 requires xs==[2] ensures \
     foldl(sub,seed,xs)==foldl(sub,seed,xs)do end";
    "fun before()ensures foldl(fun(acc:I64,item:I64)=>1/(item-1),0,[1])==0 do end";
    "fun emptyIndex[n:Nat](xs:Array[Integer,n])ensures scanl(add,toInteger(0),xs)[n+1]==0 do end";
    "fun emptyIndex(xs:Array[Integer,0])ensures sums(xs)[0]==0 do end";
    "fun bounded[n:Nat](xs:Array[I64,n])ensures size(scanl(add,0,xs))==n+1 do end";
    "fun bare[n:Nat](f:fn(I64,I64)->I64,xs:Array[I64,n])ensures foldl(f,0,xs)==foldl(f,0,xs)do end";
    "fun shape(seed:Bytes,xs:Array[Bytes,1])do have \
     foldl(fun(acc:Array[Nat,2],item:Bytes)=>acc,seed,xs)==seed by arithmetic end";
  ]

let good_program source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (e : Prove.evidence) ->
        if not (Prove.proved e) then Printf.eprintf "%s: %s\n%!" e.subject e.goal)
      report.goals;
  ensure (Prove.success report) source;
  ignore (Prove.admit program);
  program

let () =
  let template =
    Syntax.parse ~file:"literal-fold-model.l"
      "theorem bound():foldl(sub,seedValue,inputValues)==expectedValue proof show \
       foldl(sub,seedValue,inputValues)==expectedValue by arithmetic end"
  in
  let theorem = List.hd template.theorems in
  let random = Random.State.make [| 0x464f4c44; 0x524c |] in
  let pool =
    [| Z.of_int64 Int64.min_int; Z.of_int64 Int64.max_int; Z.zero; Z.one; Z.minus_one; Z.of_int 3 |]
  in
  let runtime =
    checked
      "fun left[n:Nat](xs:Array[I64,n],seed:I64) => (r:I64)do return foldl(sub,seed,xs)end fun \
       right[n:Nat](xs:Array[I64,n],seed:I64) => (r:I64)do return foldr(sub,seed,xs)end fun \
       scan[n:Nat](xs:Array[I64,n],seed:I64) => exists k:Nat.(r:Array[I64,k])do return \
       scanl(sub,seed,xs)end"
    |> Prove.admit
  in
  for sample = 0 to 119 do
    let values =
      List.init (sample mod 6) (fun _ -> pool.(Random.State.int random (Array.length pool)))
    in
    let seed = pool.(Random.State.int random (Array.length pool)) in
    List.iter
      (fun (operation, entry) ->
        let steps = if operation = "foldr" then List.rev values else values in
        let result =
          List.fold_left
            (fun state item ->
              match state with
              | Error () -> Error ()
              | Ok (acc, prefix) ->
                  let next = if operation = "foldr" then Z.sub item acc else Z.sub acc item in
                  if Z.fits_int64 next then Ok (next, prefix @ [ next ]) else Error ())
            (Ok (seed, [ seed ]))
            steps
        in
        let expected = match result with Ok (value, _) -> value | Error () -> Z.zero in
        let rec expression (source : Syntax.expr) =
          let node =
            match source.node with
            | Syntax.Name "foldl" -> Syntax.Name operation
            | Syntax.Name "seedValue" -> Syntax.Number seed
            | Syntax.Name "inputValues" ->
                Syntax.Vector
                  (List.map (fun value -> Syntax.expr source.span (Syntax.Number value)) values)
            | Syntax.Name "expectedValue" ->
                if operation = "scanl" then
                  Syntax.Vector
                    (List.map
                       (fun value -> Syntax.expr source.span (Syntax.Number value))
                       (match result with Ok (_, prefix) -> prefix | Error () -> []))
                else Syntax.Number expected
            | Syntax.Call (f, args) -> Syntax.Call (expression f, List.map expression args)
            | Syntax.Binary (op, a, b) -> Syntax.Binary (op, expression a, expression b)
            | node -> node
          in
          { source with node }
        in
        let proof =
          List.map
            (function
              | Syntax.Show (claim, reference) -> Syntax.Show (expression claim, reference)
              | _ -> assert false)
            theorem.proof
        in
        let program =
          Elaborate.check
            {
              template with
              theorems = [ { theorem with proposition = expression theorem.proposition; proof } ];
            }
        in
        ensure
          (Prove.success (Prove.run program) = match result with Ok _ -> true | _ -> false)
          "ordered-domain proof differs from independent checked-i64 step model";
        let actual =
          Interpret.run runtime ~entry
            [
              Interpret.Vector
                (Array.of_list (List.map (fun value -> Interpret.Num (Syntax.I64, value)) values));
              Interpret.Num (Syntax.I64, seed);
            ]
        in
        ensure
          (match (actual, result) with
          | Ok (Interpret.Num (_, value)), Ok (expected, _) when operation <> "scanl" ->
              Z.equal value expected
          | Ok (Interpret.Vector values), Ok (_, prefix) when operation = "scanl" ->
              Array.to_list values
              = List.map (fun value -> Interpret.Num (Syntax.I64, value)) prefix
          | Error failure, Error () -> String.starts_with ~prefix:"Overflow" failure.message
          | _ -> false)
          "ordered execution differs from independent checked-i64 step model")
      [ ("foldl", "left"); ("foldr", "right"); ("scanl", "scan") ]
  done;
  List.iter (fun source -> ignore (good_program source)) good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source;
      if Core.proofs program <> [] then
        ensure
          (try
             ignore (Prove.admit program);
             false
           with Diagnostic.Error _ -> true)
          ("undefined fold claim admitted: " ^ source))
    bad;
  let program = good_program (read "../examples/ordered_folds.l") in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "ordered fold replay";
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-39" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "pre-ordered-fold report replayed";
  ensure
    (List.exists
       (fun (e : Prove.evidence) -> List.mem "trusted ordered fold and scan rules" e.dependencies)
       report.goals)
    "ordered fold dependencies missing";
  let admitted = Prove.admit program in
  let natural =
    good_program
      "total fun sumLoop[n:Nat](xs:Array[Nat,n],seed:Nat) => (r:Nat)ensures r==foldl(add,seed,xs)do \
       var i:Nat=0 var acc=seed while i<n invariant i<=n invariant acc==foldl(add,seed,take(i,xs)) \
       decreases n-i do acc:=acc+xs[i]i:=i+1 end return acc end fun main() => (r:Nat)do return \
       sumLoop([3,7,11],2)end"
    |> Prove.admit
  in
  ensure
    (match Interpret.run natural ~entry:"main" [] with
    | Ok value -> Interpret.display value = "23"
    | _ -> false)
    "Nat fold-prefix loop interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true natural ~entry:"main";
      let status, result, errors = execute output [] in
      ensure (status = Unix.WEXITED 0 && result = "23" && errors = "") "Nat fold-prefix loop native");
  let loop = good_program (read "../examples/ordered_fold_loop.l") |> Prove.admit in
  ensure
    (match Interpret.run loop ~entry:"main" [] with
    | Ok value -> Interpret.display value = "-7"
    | _ -> false)
    "fold-prefix loop interpreter";
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "(-3,-1,[0,-1,-3])"
    | _ -> false)
    "ordered fold interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "(-3,-1,[0,-1,-3])" && errors = "")
        "ordered fold native");
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      with_file "" (fun output ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted
            ~entry:"main";
          let status, result, errors = execute output [] in
          ensure
            (match expected with
            | Ok value -> status = Unix.WEXITED 0 && result = value && errors = ""
            | Error prefix ->
                status = Unix.WEXITED 2 && result = "" && String.starts_with ~prefix errors)
            "native ordered overflow/domain model"))
    [
      ( "fun main() => (r:I64)do return foldl(add,0,[9223372036854775807,1,-1])end",
        Error "Overflow" );
      ( "fun main() => (r:I64)do return foldr(add,0,[9223372036854775807,1,-1])end",
        Ok "9223372036854775807" );
      ( "fun main() => (r:Array[I64,4])do return scanl(add,0,[9223372036854775807,1,-1])end",
        Error "Overflow" );
      ( "fun main() => (r:I64)do return foldr(fun(item:I64,acc:I64)=>item*2-acc,7,[3,11])end",
        Ok "-9" );
    ];
  with_file ".l" (fun source ->
      write source
        "fun main()do have foldl(add,0,[9223372036854775807,1,-1])==9223372036854775807 by \
         arithmetic end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "fold overflow admission differs by execution mode")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "folds.l"
      and main = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter (fun path -> if Sys.file_exists path then Sys.remove path) [ library; main ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Folds export theorem left[n:Nat](xs:Array[Integer,n]): \
             foldl(sub,toInteger(0),xs)==-sum(xs)proof induct xs do case empty do show \
             foldl(sub,toInteger(0),xs)==-sum(xs)by arithmetic end case append do have \
             foldl(sub,toInteger(0),take(n-1,xs))==-sum(take(n-1,xs))by induction show \
             foldl(sub,toInteger(0),xs)==-sum(xs)by induction end end end";
          write main
            "import \"folds.l\"as F fun use[n:Nat](xs:Array[Integer,n]) => (r:Integer) ensures \
             r==-sum(xs)do have foldl(sub,toInteger(0),xs)==-sum(xs)by F::left(xs) return \
             foldl(sub,toInteger(0),xs)end fun main() => (r:Integer)do return use([3,7])end";
          let imported = L_language.Modules.load ~file:main |> Elaborate.check in
          let report = Prove.run imported in
          ensure (Prove.success report) "imported ordered fold theorem";
          let record = Prove.json imported report in
          ensure (Prove.replay imported record) "imported fold replay";
          ensure
            (List.exists
               (fun (e : Prove.evidence) ->
                 e.subject = "use"
                 && List.mem "trusted ordered fold and scan rules" e.dependencies
                 && List.mem "theorem:Folds::left" e.dependencies)
               report.goals)
            "fold dependency lost across import";
          let admitted = Prove.admit imported in
          ensure
            (match Interpret.run admitted ~entry:"main" [] with
            | Ok value -> Interpret.display value = "-10"
            | _ -> false)
            "imported fold interpreter"));
  Printf.printf
    "%d ordered fold, scan, prefix, domain, overflow, replay, and native checks passed\n" !checks
