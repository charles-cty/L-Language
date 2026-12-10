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
  let path = Temp.file "l-buffer-view-" suffix in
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

let checked source = Elaborate.parse_and_check ~file:"buffer-views.l" source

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
      | _, output, errors -> failwith ("native buffer views: " ^ output ^ errors))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok value -> value | Error message -> message

let cases =
  [
    ( "fn main() returns (r:Nat[2]) do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) borrow \
       bufferView(b) as view do borrow splitMut(view,0) as (left,right) do fill(right,11) end end \
       return bufferValues(b) end end",
      Ok "[11,11]" );
    ( "fn main() returns (r:Nat[2]) do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) borrow \
       bufferView(b) as view do borrow splitMut(view,viewLength(view)) as (left,right) do \
       fill(left,11) end end return bufferValues(b) end end",
      Ok "[11,11]" );
    ( "fn main() returns (r:Unit) do buffer b:Nat capacity 0 do borrow bufferView(b) as view do \
       viewWrite(view,0,1/0) end end return () end",
      Error "DivisionByZero" );
    ( "fn main() returns (r:Unit) do buffer b:Nat capacity 0 do borrow \
       splitMutChecked(b,9223372036854775807) as (left,right) do end end return () end",
      Error "BoundsError" );
    ( "fn aborted[e:Fail[Bytes]]() returns (r:Bytes) effects {e} do region work do buffer b:Nat \
       capacity 4 do assert tryAppend(b,[3,7,11]) borrow bufferView(b) as view do borrow \
       splitMutChecked(view,1) as (left,right) do viewWrite(right,0,13) return perform \
       e.fail(values(right)) end end end end end fn main() returns (r:Bytes) do return handle \
       e:Fail[Bytes] in aborted[e]() with return x=>x fail(xs)=>xs end end",
      Ok "[13,11]" );
    ( "fn get[c:Reader[Unit]]() returns (r:Unit) effects {c} do return perform c.get() end fn \
       main() returns (r:Nat[2]) do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) borrow \
       bufferView(b) as view do borrow splitMutChecked(view,1) as (left,right) do let \
       applied=handle c:Reader[Unit] in get[c]() with return x=>x get() resume k=>resume \
       k(viewWrite(right,0,left[0]+1)) end end end return bufferValues(b) end end",
      Ok "[3,4]" );
    ( "fn main() returns (r:Nat[3]) do buffer b:Nat capacity 5 do assert tryAppend(b,[3,7,11]) \
       borrow bufferView(b) as view do fill(view,5) end return bufferValues(b) end end",
      Ok "[5,5,5]" );
    ( "fn main() returns (r:Nat) do buffer b:Nat capacity 100 do return (handle c:Reader[Nat] in \
       perform c.get() with return x=>x get() resume k=>resume k(0) end) end end",
      Ok "0" );
    ( "fn main() returns (r:Nat[0]) do buffer b:Nat capacity 5 do borrow bufferView(b) as view do \
       assert viewLength(view)==0 fill(view,7) end return bufferValues(b) end end",
      Ok "[]" );
    ( "fn main() returns (r:Nat[4]) do buffer b:Nat capacity 4 do assert tryAppend(b,[3,7]) let \
       before=bufferValues(b) borrow bufferView(b) as view do viewWrite(view,1,11) assert \
       view[0]==3 end bufferReserve(b,7) assert tryAppend(b,[13,17]) assert before==[3,7] return \
       bufferValues(b) end end",
      Ok "[3,11,13,17]" );
    ( "fn main() returns (r:Nat[3]) do buffer b:Nat capacity 5 do assert tryAppend(b,[3,7,11]) \
       borrow splitMutChecked(b,1) as (left,right) do assert independent(left,right) fill(left,13) \
       fill(right,17) end return bufferValues(b) end end",
      Ok "[13,17,17]" );
    ( "fn main() returns (r:Nat[4]) do buffer b:Nat capacity 8 do assert tryAppend(b,[3,7,11,13]) \
       borrow bufferView(b) as view do borrow splitMutChecked(view,3) as (left,right) do borrow \
       splitMutChecked(left,1) as (a,c) do assert independent(a,c) assert independent(a,right) \
       assert independent(c,right) fill(a,17) fill(c,19) fill(right,23) end end end return \
       bufferValues(b) end end",
      Ok "[17,19,19,23]" );
    ( "fn main() returns (r:Nat[4]) do var xs:Nat[4]=[3,7,11,13] let before=xs borrow \
       splitMut(xs,3) as (left,right) do borrow splitMutChecked(left,1) as (a,c) do fill(a,17) \
       fill(c,19) fill(right,23) end end assert before==[3,7,11,13] return xs end",
      Ok "[17,19,19,23]" );
    ( "fn main() returns (r:Nat[3]) do var xs:Nat[3]=[3,7,11] borrow splitMutChecked(xs,1) as \
       (left,right) do region work do fill(left,13) end fill(right,17) end return xs end",
      Ok "[13,17,17]" );
    ( "fn main() returns (r:Nat[3]) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7,11]) \
       borrow bufferView(b) as view do return values(view) end end end",
      Ok "[3,7,11]" );
    ( "fn main() returns (r:Nat[2]) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7,11]) \
       borrow splitMutChecked(b,1) as (left,right) do return values(right) end end end",
      Ok "[7,11]" );
    ( "fn main() returns (r:Nat[2]) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7]) var \
       published:Nat[2]=[0,0] borrow bufferView(b) as view do region work do \
       published:=values(view) end fill(view,11) end return published end end",
      Ok "[3,7]" );
    ( "fn main() returns (r:Nat[3]) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7]) let \
       ignored=handle e:Fail[Nat] in (handle c:Reader[Nat] in perform c.get() with return x=>x \
       get() resume k=>resume k(7) end) with return x=>x fail(code)=>code end borrow bufferView(b) \
       as view do fill(view,11) end assert tryAppend(b,[13]) return bufferValues(b) end end",
      Ok "[11,11,13]" );
    ( "fn abort[e:Fail[Nat]]() returns (r:Nat) effects {e} do buffer temporary:Nat capacity 3 do \
       borrow bufferView(temporary) as view do return perform e.fail(viewLength(view)) end end end \
       fn main() returns (r:Nat) do return handle e:Fail[Nat] in abort[e]() with return x=>x \
       fail(code)=>code+1 end end",
      Ok "1" );
    ( "fn main() returns (r:Nat[2]) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7]) borrow \
       bufferView(b) as view do fill(view,11) end borrow bufferView(b) as next do \
       viewWrite(next,1,13) end return bufferValues(b) end end",
      Ok "[11,13]" );
    ( "fn main() returns (r:Nat[0]) do buffer b:Nat capacity 0 do borrow splitMutChecked(b,0) as \
       (left,right) do assert independent(left,right) fill(left,7) fill(right,11) end return \
       bufferValues(b) end end",
      Ok "[]" );
    ( "fn main() returns (r:Nat) do buffer b:Nat capacity 8 do assert tryAppend(b,[3,7]) borrow \
       splitMutChecked(b,3) as (left,right) do fill(left,11) end return 7 end end",
      Error "BoundsError" );
    ( "fn main() returns (r:Nat) do buffer b:Nat capacity 8 do assert tryAppend(b,[3,7]) borrow \
       bufferView(b) as view do return view[2] end end end",
      Error "BoundsError" );
    ( "fn main() returns (r:Nat) do buffer b:Nat capacity 8 do assert tryAppend(b,[3,7]) borrow \
       bufferView(b) as view do viewWrite(view,2,11) end return 7 end end",
      Error "BoundsError" );
    ( "fn main() returns (r:Nat) do buffer b:Nat capacity 0 do borrow bufferView(b) as view do \
       return view[0] end end end",
      Error "BoundsError" );
    ( "fn main() returns (r:Nat) do var xs:Nat[2]=[3,7] borrow splitMutChecked(xs,3) as \
       (left,right) do fill(left,11) end return 7 end",
      Error "BoundsError" );
    ( "fn main() returns (r:Nat) do var xs:Nat[2]=[3,7] borrow splitMut(xs,1) as (left,right) do \
       borrow splitMutChecked(left,2) as (a,b) do fill(a,11) end end return 7 end",
      Error "BoundsError" );
    ( "fn main() returns (r:Nat[2]) do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) borrow \
       bufferView(b) as view do let applied=handle c:Reader[Unit] in perform c.get() with return \
       x=>x get() resume k=>resume k(fill(view,11)) end end return bufferValues(b) end end",
      Ok "[11,11]" );
    ( "fn main() returns (r:Bool[2]) do buffer b:Bool capacity 2 do assert \
       tryAppend(b,[true,false]) borrow bufferView(b) as view do viewWrite(view,0,false) assert \
       not view[0] end return bufferValues(b) end end",
      Ok "[false,false]" );
  ]

let rejected =
  [
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do \
     bufferReserve(b,3) end end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do let \
     ok=tryAppend(b,[3]) end end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do let \
     n=bufferLength(b) end end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do \
     borrow bufferView(b) as other do fill(other,3) end end end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do let \
     alias=view end end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do let \
     f=fn()=>viewLength(view) end end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do let \
     v=[view] end end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow splitMutChecked(b,0) as \
     (left,right) do borrow splitMutChecked(left,0) as (a,c) do fill(left,7) end end end return () \
     end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do \
     assert independent(view,view) end end return () end";
    "fn main() returns (r:Unit) do buffer a:Nat capacity 2 do buffer b:Nat capacity 2 do borrow \
     bufferView(a) as left do borrow bufferView(b) as right do assert independent(left,right) end \
     end end end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow splitMut(b,0) as (left,right) \
     do fill(left,7) end end return () end";
    "fn main() returns (r:Unit) do var xs:Nat[2]=[3,7] borrow bufferView(xs) as view do \
     fill(view,7) end return () end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as b do \
     fill(b,7) end end return () end";
    "fn main() returns (r:Nat) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do end \
     return viewLength(view) end end";
    "fn main() returns (r:Unit) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do \
     viewWrite(view,0,true) end end return () end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let p =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith (Printf.sprintf "view case %d: %s" index (Diagnostic.render (at, message)))
      in
      let result = interpreted p in
      ensure (matches expected result)
        (Printf.sprintf "view interpreter %d: %s" index (describe result));
      let result = native p in
      ensure (matches expected result) (Printf.sprintf "view native %d: %s" index (describe result)))
    cases;
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source |> Prove.admit);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "view rejection %d" index))
    rejected;
  let no_allocation =
    checked
      "fn main() returns (r:Nat) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7]) borrow \
       bufferView(b) as view do borrow splitMutChecked(view,1) as (left,right) do fill(right,11) \
       return left[0] end end end end"
    |> Prove.admit
  in
  for elements = 4 to 6 do
    let limits = { Interpret.default_limits with elements } in
    let expected = if elements < 5 then Error "ResourceExhausted" else Ok "3" in
    ensure
      (matches expected (interpreted ~limits no_allocation))
      "view metadata interpreter allocation boundary";
    ensure
      (matches expected (native ~limits no_allocation))
      "view metadata native allocation boundary"
  done;
  let invalid =
    checked
      "fn main() returns (r:Nat) do var xs:Nat[1]=[3] borrow splitMutChecked(xs,2) as (left,right) \
       do end return 7 end"
    |> Prove.admit
  in
  let limits = { Interpret.default_limits with elements = 1 } in
  ensure
    (matches (Error "BoundsError") (interpreted ~limits invalid))
    "checked split bounds must precede snapshot allocation interpreter";
  ensure
    (matches (Error "BoundsError") (native ~limits invalid))
    "checked split bounds must precede snapshot allocation native";
  let repeated =
    checked
      "fn main() returns (r:Nat) do buffer b:Nat capacity 20000 do assert tryAppend(b,iota(20000)) \
       var i:Nat=0 while i<256 do borrow bufferView(b) as view do borrow \
       splitMutChecked(view,10000) as (left,right) do fill(left,17) fill(right,23) end end i:=i+1 \
       end borrow bufferView(b) as view do return view[19999] end end end"
    |> Prove.admit
  in
  let limits = { Interpret.steps = 1000000; elements = 40000 } in
  ensure
    (matches (Ok "23") (interpreted ~limits repeated))
    "repeated views must not allocate snapshots interpreter";
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~limits repeated
        ~entry:"main";
      let status, output, errors =
        execute "/usr/bin/prlimit" [ "--as=67108864"; "--"; executable ]
      in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "23" && errors = "")
        ("repeated native views must share initialized storage: " ^ errors));
  let model =
    checked
      "fn edit[n:Nat](xs:I64[n],first:Nat,second:Nat) returns (r:I64[n]) do buffer b:I64 capacity \
       n do assert tryAppend(b,xs) borrow bufferView(b) as view do borrow \
       splitMutChecked(view,first) as (left,right) do borrow splitMutChecked(left,second) as (a,c) \
       do fill(a,17) fill(c,19) fill(right,23) end end end return bufferValues(b) end end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x56494557; 2026; 12; 10 |] in
  for sample = 0 to 599 do
    let n = sample mod 13 in
    let first = Random.State.int random (n + 2) in
    let second = Random.State.int random (first + 2) in
    let nat n = Interpret.Num (Syntax.Nat, Z.of_int n)
    and integer n = Interpret.Num (Syntax.I64, Z.of_int n) in
    let input = Interpret.Vector (Array.init n (fun i -> integer (i - 7))) in
    let actual = Interpret.run model ~entry:"edit" [ input; nat first; nat second ] in
    let expected =
      if first > n || second > first then Error "BoundsError"
      else
        Ok
          (Interpret.Vector
             (Array.init n (fun i ->
                  integer (if i < second then 17 else if i < first then 19 else 23))))
    in
    ensure
      (match (expected, actual) with
      | Ok x, Ok y -> Interpret.equal x y
      | Error prefix, Error e -> String.starts_with ~prefix e.message
      | _ -> false)
      "independent nested buffer view model"
  done;
  let proof =
    checked
      "fn change[n:Nat](xs:I64[n]) returns (r:Nat) ensures r==7 do buffer b:I64 capacity n do let \
       appended=tryAppend(b,xs) borrow bufferView(b) as view do fill(view,11) end return 7 end end"
  in
  let report = Prove.run proof in
  ensure (Prove.success report) "constant contract across view writes";
  let evidence = Prove.json proof report in
  ensure (Prove.replay proof evidence) "buffer view proof replay";
  let stale =
    match evidence with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-12" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay proof stale)) "pre-view proof rules replayed";
  let length_proof =
    checked
      "fn length() returns (r:Nat) ensures r>=0 do buffer b:Nat capacity 3 do borrow bufferView(b) \
       as view do return viewLength(view) end end end"
  in
  ensure (Prove.success (Prove.run length_proof)) "view length nonnegative proof";
  let wrong =
    checked
      "fn change(xs:Nat[2]) returns (r:Nat[2]) ensures r==xs do buffer b:Nat capacity 2 do assert \
       tryAppend(b,xs) borrow bufferView(b) as view do fill(view,11) end return bufferValues(b) \
       end end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "view write preserved an invalid buffer equality";
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "views.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun file -> if Sys.file_exists file then Sys.remove file)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Views signature fn change[n:Nat](xs:I64[n]) returns (r:I64[n]) end fn \
             change[m:Nat](input:I64[m]) returns (result:I64[m]) do buffer b:I64 capacity m do \
             assert tryAppend(b,input) borrow bufferView(b) as view do borrow \
             splitMutChecked(view,0) as (left,right) do fill(right,11) end end return \
             bufferValues(b) end end";
          write application
            "import \"views.l\" as V fn main() returns (r:I64[2]) do return V::change([3,7]) end";
          let p = L_language.Modules.load ~file:application |> Elaborate.check |> Prove.admit in
          ensure (matches (Ok "[11,11]") (interpreted p)) "module view binding interpreter";
          ensure (matches (Ok "[11,11]") (native p)) "module view binding native"));
  with_file ".facts" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      Fun.protect
        ~finally:(fun () ->
          Array.iter
            (fun file -> Sys.remove (Filename.concat directory file))
            (Sys.readdir directory);
          Unix.rmdir directory)
        (fun () ->
          let p =
            checked
              "fn main() returns (r:Unit) do buffer b:Nat capacity 4 do assert \
               tryAppend(b,[3,7,11,13]) borrow bufferView(b) as view do borrow \
               splitMutChecked(view,3) as (left,right) do borrow splitMutChecked(left,1) as (a,c) \
               do viewWrite(a,0,right[0]) fill(c,17) end end end borrow splitMutChecked(b,2) as \
               (otherLeft,otherRight) do fill(otherRight,19) end end return () end"
          in
          let projection = Facts.project p in
          Facts.run ~rules:"../analysis/analysis.dl" ~directory p;
          let binding name =
            (List.find
               (fun (s : Facts.symbol) -> s.category = "binding" && s.name = name)
               projection.symbols)
              .id
          in
          let has relation a b =
            List.mem { Facts.relation; fields = [ binding a; binding b ] } projection.facts
          in
          ensure
            (has "Disjoint" "a" "right" && has "Disjoint" "c" "right")
            "nested descendant disjoint facts";
          ensure (not (has "Disjoint" "a" "otherRight")) "different borrow generations conflated";
          let overlaps =
            read (Filename.concat directory "MayOverlap.csv") |> String.split_on_char '\n'
          in
          let pair a b = Printf.sprintf "%d\t%d" (binding a) (binding b) in
          ensure
            (not (List.mem (pair "a" "right") overlaps))
            "disjoint descendants still overlap in Souffle";
          ensure
            (List.mem (pair "a" "otherRight") overlaps)
            "separate generations lost conservative overlap";
          let rows = read (Filename.concat directory "MayRead.csv") |> String.trim in
          ensure (rows <> "") "view read omitted from resource analysis"));
  with_file ".l" (fun file ->
      write file (read "../examples/buffer_views.l");
      let status, output, errors = execute "../bin/main.exe" [ "run"; file ] in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "[17,19,19,23]" && errors = "")
        ("view CLI: " ^ errors));
  with_file ".l" (fun file ->
      write file
        "fn main() returns (r:Nat) do var xs:Nat[1]=[3] borrow splitMutChecked(xs,2) as \
         (left,right) do end return 7 end";
      let status, _, errors = execute "../bin/main.exe" [ "check"; file ] in
      ensure (status = Unix.WEXITED 0 && errors = "") "checked split CLI structural admission";
      let status, _, errors = execute "../bin/main.exe" [ "run"; file ] in
      ensure
        (status = Unix.WEXITED 2 && String.ends_with ~suffix:"BoundsError\n" errors)
        "checked split CLI interpreter boundary";
      List.iter
        (fun options ->
          with_file "" (fun executable ->
              let status, _, errors =
                execute "../bin/main.exe"
                  ([
                     "build";
                     file;
                     "--runtime";
                     "../runtime/l_runtime.h";
                     "--sanitize";
                     "-o";
                     executable;
                   ]
                  @ options)
              in
              ensure (status = Unix.WEXITED 0) ("checked split CLI native build: " ^ errors);
              let status, _, errors = execute executable [] in
              ensure
                (status = Unix.WEXITED 2 && String.trim errors = "BoundsError")
                "native build policies changed checked split boundary"))
        [ []; [ "--development" ] ]);
  Printf.printf "%d buffer-view, nested-borrow, boundary, lifetime, and native checks passed\n"
    !checks
