open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"buffer-reuse.l" source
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
  let path = Temp.file "l-buffer-reuse-" suffix in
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

let interpreted ?(limits = Interpret.default_limits) program =
  match Interpret.run ~limits program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let native ?(limits = Interpret.default_limits) ?(sanitize = true) ?address_space program =
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize ~limits program ~entry:"main";
      let executable, arguments =
        match address_space with
        | None -> (output, [])
        | Some bytes -> ("/usr/bin/prlimit", [ "--as=" ^ string_of_int bytes; "--"; output ])
      in
      match execute executable arguments with
      | Unix.WEXITED 0, result, "" -> Ok result
      | Unix.WEXITED 2, "", errors -> Error errors
      | _, result, errors -> failwith (result ^ errors))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let cases =
  [
    ( "fun length[f:Fail[Nat]](b:borrow Buffer[Nat]) => (r:Nat)effects{f}do return perform \
       f.fail(7)end fun main() => (r:Array[Nat,2])do buffer b:Nat capacity 2 do assert \
       tryAppend(b,[3,7])return handle f:Fail[Nat]in if bufferTruncate(b,length[f](b))==()then \
       bufferValues(b)else bufferValues(b)end with return result=>result \
       fail(error)=>bufferValues(b)end end end",
      Ok "[3,7]" );
    ( "fun main() => (r:Array[Nat,1])do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7])return \
       handle f:Fail[Nat]in if bufferTruncate(b,1)==()then perform f.fail(7)else \
       bufferValues(b)end with return result=>result fail(error)=>bufferValues(b)end end end",
      Ok "[3]" );
    ( "fun main() => (r:Array[Nat,0])do buffer b:Nat capacity 0 do bufferTruncate(b,0) return \
       bufferValues(b)end end",
      Ok "[]" );
    ( "fun main() => (r:(Nat,Nat))do buffer b:Nat capacity 7 do bufferTruncate(b,0) \
       return(bufferLength(b),bufferCapacity(b))end end",
      Ok "(0,7)" );
    ( "fun main() => (r:Array[Nat,3])do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[3,7,11])bufferTruncate(b,3)return bufferValues(b)end end",
      Ok "[3,7,11]" );
    ( "fun main() => (r:Array[Nat,2])do buffer b:Nat capacity 4 do assert \
       tryAppend(b,[3,7,11])bufferTruncate(b,1)assert tryAppend(b,[19])return bufferValues(b)end \
       end",
      Ok "[3,19]" );
    ( "fun main() => (r:(Array[Nat,3],Array[Nat,2]))do buffer b:Nat capacity 4 do assert \
       tryAppend(b,[3,7,11])let saved=bufferValues(b) bufferTruncate(b,0)assert \
       tryAppend(b,[19,23])return(saved,bufferValues(b))end end",
      Ok "([3,7,11],[19,23])" );
    ( "fun main() => (r:Array[Bool,2])do buffer b:Bool capacity 3 do assert \
       tryAppend(b,[true,false,true])bufferTruncate(b,1)assert tryAppend(b,[false])return \
       bufferValues(b)end end",
      Ok "[true,false]" );
    ( "fun main() => (r:Array[I64,2])do buffer b:I64 capacity 3 do assert \
       tryAppend(b,[-3,7,11])bufferTruncate(b,1)assert tryAppend(b,[-19])return bufferValues(b)end \
       end",
      Ok "[-3,-19]" );
    ( "fun main() => (r:Array[Nat,2])do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[3,7,11])bufferTruncate(b,1)bufferReserve(b,5)assert tryAppend(b,[19])return \
       bufferValues(b)end end",
      Ok "[3,19]" );
    ( "fun main() => (r:Array[Nat,2])do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7])region \
       scratch do bufferTruncate(b,1)end assert tryAppend(b,[11])return bufferValues(b)end end",
      Ok "[3,11]" );
    ( "fun main() => (r:Array[Nat,2])do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7,11])borrow \
       bufferView(b)as view do fill(view,19)end bufferTruncate(b,2)borrow bufferView(b)as view do \
       viewWrite(view,1,23)end return bufferValues(b)end end",
      Ok "[19,23]" );
    ("fun main()do buffer b:Nat capacity 1 do bufferTruncate(b,1)end end", Error "BoundsError");
    ( "fun main()do buffer b:Nat capacity 4 do assert tryAppend(b,[3,7])bufferTruncate(b,3)end end",
      Error "BoundsError" );
    ( "fun main()do buffer b:Nat capacity 1 do bufferTruncate(b,9223372036854775807)end end",
      Error "BoundsError" );
    ( "fun main() => (r:Nat)do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[3,7,11])bufferTruncate(b,1)borrow bufferView(b)as view do return view[1]end \
       end end",
      Error "BoundsError" );
    ( "fun main() => (r:Nat)do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[3,7,11])bufferTruncate(b,0)return bufferValues(b)[0]end end",
      Error "BoundsError" );
  ]

let good =
  [
    "total fun drain(b:borrow Buffer[Nat])ensures bufferLength(b)==0 ensures \
     bufferCapacity(b)==old(bufferCapacity(b))do var remaining=bufferLength(b) while remaining>0 \
     invariant remaining==bufferLength(b) invariant bufferCapacity(b)==old(bufferCapacity(b)) \
     decreases remaining do bufferTruncate(b,remaining-1) remaining:=remaining-1 end end";
    "fun trim(b:borrow Buffer[Nat],n:Nat)requires n<=bufferLength(b)ensures bufferLength(b)==n \
     ensures bufferValues(b)==take(n,old(bufferValues(b)))ensures \
     bufferCapacity(b)==old(bufferCapacity(b))do bufferTruncate(b,n)end";
    "fun reset(b:borrow Buffer[Nat])ensures bufferLength(b)==0 ensures \
     bufferCapacity(b)==old(bufferCapacity(b))do bufferTruncate(b,0)end";
    "fun same(b:borrow Buffer[Nat])ensures bufferValues(b)==old(bufferValues(b))do \
     bufferTruncate(b,bufferLength(b))end";
    "fun separate(a:borrow Buffer[Nat],b:borrow Buffer[Nat])ensures \
     bufferValues(b)==old(bufferValues(b))do bufferTruncate(a,0)end";
    "fun reuse(b:borrow Buffer[Nat])requires bufferCapacity(b)>=1 ensures bufferValues(b)==[19]do \
     bufferTruncate(b,0)assert tryAppend(b,[19])end";
    "fun failure[f:Fail[Nat]](b:borrow Buffer[Nat])effects{f}fails error:Nat ensures error==7 and \
     bufferLength(b)==0 do bufferTruncate(b,0)return perform f.fail(7)end";
  ]

let bad =
  [
    "fun stale(b:borrow Buffer[Nat])requires bufferLength(b)>0 ensures \
     bufferLength(b)==old(bufferLength(b))do bufferTruncate(b,0)end";
    "fun unchanged(b:borrow Buffer[Nat])requires bufferLength(b)>0 ensures \
     bufferValues(b)==old(bufferValues(b))do bufferTruncate(b,0)end";
    "fun capacity(b:borrow Buffer[Nat])requires bufferCapacity(b)>0 ensures bufferCapacity(b)==0 do \
     bufferTruncate(b,0)end";
    "fun falseClaim()do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7])have bufferLength(b)==2 \
     by arithmetic bufferTruncate(b,1)have bufferLength(b)==2 by arithmetic end end";
    "fun noTail()do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7])bufferTruncate(b,1)have \
     bufferValues(b)[1]==7 by arithmetic end end";
    "fun loop()do var i:Nat=0 buffer b:Nat capacity 1 do while i<1 invariant false do \
     bufferTruncate(b,0)have false by arithmetic i:=i+1 end end end";
  ]

let rejected =
  [
    "fun bad()do buffer b:Nat capacity 1 do borrow bufferView(b)as v do bufferTruncate(b,0)end end \
     end";
    "fun bad()do buffer b:Nat capacity 1 do borrow splitMutChecked(b,0)as(a,c)do \
     bufferTruncate(b,0)end end end";
    "fun trim(b:borrow Buffer[Nat])do bufferTruncate(b,0)end fun bad()do buffer b:Nat capacity 1 do \
     borrow bufferView(b)as v do trim(b)end end end";
    "fun spec(b:borrow Buffer[Nat])ensures bufferTruncate(b,0)==()do end";
    "fun bad()do buffer b:Nat capacity 1 do bufferTruncate(b,true)end end";
    "fun bad()do buffer b:Nat capacity 1 do bufferTruncate(b,-1)end end";
    "fun bad()do buffer b:Nat capacity 1 do bufferTruncate(b)end end";
    "fun bad()do buffer b:Nat capacity 1 do bufferTruncate(if true then b else b end,0)end end";
    "fun bad(v:borrow MutSlice[Nat])do bufferTruncate(v,0)end";
    "fun bad()do let b=[1]bufferTruncate(b,0)end";
  ]

let () =
  List.iter
    (fun (source, expected) ->
      let program = checked source |> Prove.admit in
      ensure (matches expected (interpreted program)) source;
      ensure (matches expected (native program)) ("native: " ^ source))
    cases;
  List.iter (fun source -> ensure (Prove.success (Prove.run (checked source))) source) good;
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
          ("stale truncate claim admitted: " ^ source))
    bad;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Elaborate.parse_and_check ~file:"rejected-buffer-reuse.l" source);
           false
         with Diagnostic.Error _ -> true)
        source)
    rejected;
  let example = checked (read "../examples/buffer_reuse.l") in
  ensure (Prove.success (Prove.run example)) "buffer reuse example proof";
  let proof = Prove.json example (Prove.run example) in
  ensure (Prove.replay example proof) "buffer reuse replay";
  let stale =
    match proof with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-38" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example stale)) "pre-truncation proof rules replayed";
  let program = Prove.admit example in
  ensure (interpreted program = Ok "([3,7,11],[19,23],4)") "buffer reuse example interpreter";
  ensure (native program = Ok "([3,7,11],[19,23],4)") "buffer reuse example native";
  let trim =
    checked "fun trim(b:borrow Buffer[Nat],n:Nat)do bufferTruncate(b,n)end" |> Prove.admit
  in
  for used = 0 to 5 do
    for cut = 0 to 6 do
      let scalar value = Interpret.Num (Syntax.Nat, Z.of_int value) in
      let data =
        Array.init 6 (fun i -> if i < used then scalar ((i * 7) + 3) else Interpret.Unit)
      in
      let original = Array.copy data in
      let owned : Interpret.buffer = { data; used; active = true; borrowed = false } in
      let outcome = Interpret.run trim ~entry:"trim" [ Interpret.Buffer owned; scalar cut ] in
      ensure
        (match outcome with
        | Ok Interpret.Unit -> cut <= used
        | Error f -> cut > used && f.message = "BoundsError"
        | _ -> false)
        "host truncate success boundary";
      ensure
        (owned.used = if cut <= used then cut else used)
        "truncate failure changed published length";
      ensure (owned.data == data && owned.data = original) "truncate allocated or wrote storage";
      ensure (owned.active && not owned.borrowed) "truncate changed borrow availability"
    done
  done;
  let argument_order =
    checked
      "fun clearThenLength(b:borrow Buffer[Nat]) => (r:Nat)do bufferTruncate(b,0)return 1 end fun \
       outer(b:borrow Buffer[Nat])do bufferTruncate(b,clearThenLength(b))end"
    |> Prove.admit
  in
  let owned : Interpret.buffer =
    {
      data = Array.make 2 (Interpret.Num (Syntax.Nat, Z.of_int 7));
      used = 2;
      active = true;
      borrowed = false;
    }
  in
  ensure
    (match Interpret.run argument_order ~entry:"outer" [ Interpret.Buffer owned ] with
    | Error failure -> failure.message = "BoundsError" && owned.used = 0 && owned.active
    | _ -> false)
    "truncate boundary checked before or rolled back argument effects";
  let operations =
    checked
      "fun truncate(b:borrow Buffer[Nat],n:Nat)do bufferTruncate(b,n)end fun append(b:borrow \
       Buffer[Nat],x:Nat) => (r:Bool)do return tryAppend(b,[x])end fun reserve(b:borrow \
       Buffer[Nat],n:Nat)do bufferReserve(b,n)end fun snapshot(b:borrow Buffer[Nat]) => exists \
       n:Nat.(r:Array[Nat,n])do return bufferValues(b)end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x524553; 0x555345 |] in
  for sample = 0 to 199 do
    let scalar value = Interpret.Num (Syntax.Nat, Z.of_int value) in
    let capacity = ref (Random.State.int random 5) in
    let model = ref [] in
    let owned : Interpret.buffer =
      { data = Array.make !capacity Interpret.Unit; used = 0; active = true; borrowed = false }
    in
    let saved = ref [] in
    let run entry arguments =
      Interpret.run operations ~entry (Interpret.Buffer owned :: arguments)
    in
    for step = 0 to 23 do
      let before = owned.data in
      (match (sample + step) mod 4 with
      | 0 ->
          let candidates =
            [|
              0; List.length !model; List.length !model + 1; Random.State.int random (!capacity + 2);
            |]
          in
          let cut = candidates.(Random.State.int random (Array.length candidates)) in
          let valid = cut <= List.length !model in
          let outcome = run "truncate" [ scalar cut ] in
          ensure
            (match outcome with
            | Ok Interpret.Unit -> valid
            | Error f -> (not valid) && f.message = "BoundsError"
            | _ -> false)
            "structured truncate outcome";
          if valid then model := List.filteri (fun index _ -> index < cut) !model;
          ensure (owned.data == before) "truncate replaced capacity storage"
      | 1 ->
          let value = (sample * 100) + step in
          let valid = List.length !model < !capacity in
          ensure
            (run "append" [ scalar value ] = Ok (Interpret.Bool valid))
            "structured append outcome";
          if valid then model := !model @ [ value ]
      | 2 ->
          let requested = Random.State.int random 8 in
          ensure
            (run "reserve" [ scalar requested ] = Ok Interpret.Unit)
            "structured reserve outcome";
          capacity := max !capacity requested
      | _ ->
          let snapshot =
            match run "snapshot" [] with Ok value -> value | Error f -> failwith f.message
          in
          saved := (snapshot, List.map scalar !model) :: !saved);
      ensure
        (owned.used = List.length !model && Array.length owned.data = !capacity)
        "structured model length/capacity";
      ensure
        (Array.to_list (Array.sub owned.data 0 owned.used) = List.map scalar !model)
        "structured model initialized prefix";
      List.iter
        (fun (snapshot, values) ->
          ensure
            (snapshot = Interpret.Vector (Array.of_list values))
            "snapshot changed after truncate/overwrite/reserve")
        !saved
    done
  done;
  let budget =
    checked
      "fun main() => (r:Array[Nat,2])do buffer b:Nat capacity 4 do assert tryAppend(b,[3,7,11]) \
       bufferTruncate(b,1)assert tryAppend(b,[19])return bufferValues(b)end end"
    |> Prove.admit
  in
  for elements = 9 to 11 do
    let limits = { Interpret.default_limits with elements } in
    let expected = if elements < 10 then Error "ResourceExhausted" else Ok "[3,19]" in
    ensure (matches expected (interpreted ~limits budget)) "truncate allocation budget interpreter";
    ensure (matches expected (native ~limits budget)) "truncate allocation budget native"
  done;
  let reclamation =
    checked
      "fun main() => (r:Nat)do buffer b:Nat capacity 20000 do var i:Nat=0 while i<128 do region \
       scratch do assert tryAppend(b,iota(20000))bufferTruncate(b,0)end i:=i+1 end return \
       bufferCapacity(b)end end"
    |> Prove.admit
  in
  ensure
    (native ~sanitize:false ~address_space:67_108_864
       ~limits:{ Interpret.steps = 10_000_000; elements = 2_580_000 }
       reclamation
    = Ok "20000")
    "buffer capacity reuse and temporary cleanup under 64 MiB";
  with_file ".facts" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      Fun.protect
        ~finally:(fun () ->
          Array.iter
            (fun name -> Sys.remove (Filename.concat directory name))
            (Sys.readdir directory);
          Unix.rmdir directory)
        (fun () ->
          let program =
            checked
              "fun truncate(b:borrow Buffer[Nat])do bufferTruncate(b,0)end fun forward(b:borrow \
               Buffer[Nat])do truncate(b)end fun main()do buffer owner:Nat capacity 3 do \
               forward(owner)end end"
          in
          let projection = Facts.project program in
          let symbol category name =
            (List.find
               (fun (s : Facts.symbol) -> s.category = category && s.name = name)
               projection.symbols)
              .id
          in
          Facts.run ~rules:"../analysis/analysis.dl" ~directory program;
          let rows relation =
            read (Filename.concat directory (relation ^ ".csv")) |> String.split_on_char '\n'
          in
          let caller = symbol "function" "main" and owner = symbol "binding" "owner" in
          ensure
            (List.mem (Printf.sprintf "%d\t%d" caller owner) (rows "MayWrite"))
            "truncate write summary did not substitute caller resource"));
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "buffer.l"
      and main = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter (fun path -> if Sys.file_exists path then Sys.remove path) [ library; main ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Buffers signature fun trim(b:borrow Buffer[Nat],n:Nat) requires \
             n<=bufferLength(b)ensures bufferLength(b)==n ensures \
             bufferValues(b)==take(n,old(bufferValues(b))) ensures \
             bufferCapacity(b)==old(bufferCapacity(b))end fun trim(b:borrow Buffer[Nat],n:Nat)do \
             bufferTruncate(b,n)end";
          write main
            "import \"buffer.l\"as B fun main() => (r:Array[Nat,3])ensures r==[3,19,23]do buffer \
             work:Nat capacity 3 do assert tryAppend(work,[3,7,11])B::trim(work,1) have \
             bufferLength(work)==1 by arithmetic assert tryAppend(work,[19,23])return \
             bufferValues(work)end end";
          let imported = L_language.Modules.load ~file:main |> Elaborate.check in
          let report = Prove.run imported in
          ensure (Prove.success report) "imported truncate contract";
          let saved = Prove.json imported report in
          ensure (Prove.replay imported saved) "imported truncate replay";
          let admitted = Prove.admit imported in
          ensure (interpreted admitted = Ok "[3,19,23]") "imported truncate interpreter";
          ensure (native admitted = Ok "[3,19,23]") "imported truncate native";
          write library
            "module Buffers signature fun trim(b:borrow Buffer[Nat],n:Nat) requires \
             n<=bufferLength(b)ensures bufferLength(b)==n ensures \
             bufferValues(b)==take(n,old(bufferValues(b))) ensures \
             bufferCapacity(b)==old(bufferCapacity(b))end fun trim(b:borrow Buffer[Nat],n:Nat)do \
             bufferTruncate(b,0)end";
          let changed = L_language.Modules.load ~file:main |> Elaborate.check in
          ensure (not (Prove.replay changed saved)) "changed truncate implementation replayed";
          ensure
            (try
               ignore (Prove.admit changed);
               false
             with Diagnostic.Error _ -> true)
            "unproved truncate contract admitted append capacity"));
  with_file ".l" (fun source ->
      write source
        "fun trim(b:borrow Buffer[Nat],n:Nat)requires n<=bufferLength(b)do bufferTruncate(b,n)end \
         fun main()do buffer b:Nat capacity 2 do trim(b,1)end end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"has an unproved precondition; execution rejected"
                     errors)
                "truncate call admission")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  Printf.printf
    "%d buffer truncation, reuse, snapshot, SCI, state, replay, and native checks passed\n" !checks
