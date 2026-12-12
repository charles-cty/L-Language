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
  let path = Temp.file "l-effect-instance-" suffix in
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

let checked source = Elaborate.parse_and_check ~file:"effect-instances.l" source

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
      | _, output, errors -> failwith ("native effects: " ^ output ^ errors))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok value -> value | Error message -> message

let reader =
  "fn get[config:Reader[I64]]() returns (r:I64) effects { config } do return perform config.get() \
   end "

let cases =
  [
    ( reader
      ^ "fn main() returns (r:I64) do return handle c:Reader[I64] in get[c]() with return x=>x \
         get() resume k=>resume k(7) end end",
      Ok "7" );
    ( "fn stop[e:Fail[Nat[2]]]() returns (r:Nat) effects {e} do return perform \
       e.fail(compress([true,false],[3,7])) end fn main() returns (r:Nat) do return handle \
       e:Fail[Bytes] in stop[e]() with return x=>x fail(xs)=>size(xs) end end",
      Error "ShapeMismatch" );
    ( "fn get[A,config:Reader[A]]() returns (r:A) effects { config } do return perform \
       config.get() end fn main() returns (r:Nat[2]) do return handle c:Reader[Nat[2]] in get[c]() \
       with return x=>x get() resume k=>resume k([3,7]) end end",
      Ok "[3,7]" );
    ( reader
      ^ "fn twice[c:Reader[I64]]() returns (r:I64) effects {c} do return get[c]()+get[c]() end fn \
         main() returns (r:I64) do return handle c:Reader[I64] in twice[c]() with return x=>x \
         get() resume k=>resume k(7) end end",
      Ok "14" );
    ( "fn diff[a:Reader[I64],b:Reader[I64]]() returns (r:I64) effects {a,b} do return perform \
       a.get()-perform b.get() end fn main() returns (r:I64) do return handle a:Reader[I64] in \
       handle b:Reader[I64] in diff[a,b]() with return x=>x get() resume k=>resume k(11) end with \
       return x=>x get() resume k=>resume k(3) end end",
      Ok "-8" );
    ( "fn diff[a:Reader[I64],b:Reader[I64]]() returns (r:I64) effects {a,b} do return perform \
       a.get()-perform b.get() end fn main() returns (r:I64) do return handle a:Reader[I64] in \
       diff[a,a]() with return x=>x get() resume k=>resume k(11) end end",
      Ok "0" );
    ( reader
      ^ "fn main() returns (r:I64) do return handle config:Reader[I64] in handle \
         config:Reader[I64] in get[config]() with return x=>x get() resume k=>resume k(perform \
         config.get()+1) end with return x=>x get() resume k=>resume k(7) end end",
      Ok "8" );
    ( "fn walk[outer:Reader[I64]](n:Nat) returns (r:I64) effects {outer} do return handle \
       local:Reader[I64] in if n==0 then perform outer.get() else walk[local](n-1) end with return \
       x=>x get() resume k=>resume k(perform outer.get()+1) end end fn main() returns (r:I64) do \
       return handle seed:Reader[I64] in walk[seed](3) with return x=>x get() resume k=>resume \
       k(10) end end",
      Ok "13" );
    ( reader
      ^ "fn main() returns (r:I64) do return handle c:Reader[I64] in get[c]() with return x=>x+1 \
         get() resume k=>resume k(7) end end",
      Ok "8" );
    ( reader
      ^ "fn main() returns (r:Result[I64,String]) do return handle c:Reader[I64] in get[c]() with \
         return x=>Ok(x) get() resume k=>resume k(7) end end",
      Ok "Ok(7)" );
    ( "fn stop[errors:Fail[I64]](x:I64) returns (r:I64) effects {errors} do return perform \
       errors.fail(x) end fn main() returns (r:I64) do return handle e:Fail[I64] in stop[e](7)+1/0 \
       with return x=>x fail(code)=>0-code end end",
      Ok "-7" );
    ( "fn stop[errors:Fail[Bytes]](n:Nat) returns (r:Bytes) effects {errors} do region work do \
       return perform errors.fail(iota(n)) end end fn main() returns (r:Bytes) do return handle \
       e:Fail[Bytes] in stop[e](3) with return x=>x fail(bytes)=>reverse(bytes) end end",
      Ok "[2,1,0]" );
    ( "fn stop[errors:Fail[String]]() returns (r:I64) effects {errors} do return perform \
       errors.fail(\"bad\") end fn main() returns (r:Result[I64,String]) do return handle \
       e:Fail[String] in stop[e]() with return x=>Ok(x) fail(message)=>Err(message) end end",
      Ok "Err(\"bad\")" );
    ( "fn stop[e:Fail[I64]](n:Nat) returns (r:I64) effects {e} do region work do let \
       temporary=iota(11) buffer b:Nat capacity 3 do let ok=tryAppend(b,[3,7]) if n==0 then return \
       perform e.fail(7) else return stop[e](n-1) end end end end fn main() returns (r:I64) do \
       return handle e:Fail[I64] in stop[e](7) with return x=>x fail(code)=>code+1 end end",
      Ok "8" );
    ( "fn stop[a:Fail[I64],b:Fail[I64]]() returns (r:I64) effects {a} do return perform a.fail(7) \
       end fn main() returns (r:I64) do return handle a:Fail[I64] in handle b:Fail[I64] in \
       stop[a,b]() with return x=>x fail(code)=>code+100 end with return x=>x fail(code)=>code+10 \
       end end",
      Ok "17" );
    ( "fn stop[e:Fail[I64]]() returns (r:I64) effects {e} do return perform e.fail(7) end fn \
       main() returns (r:I64) do return handle outer:Fail[I64] in handle inner:Fail[I64] in \
       stop[inner]() with return x=>x fail(code)=>perform outer.fail(code+1) end with return x=>x \
       fail(code)=>code+10 end end",
      Ok "18" );
    ( reader
      ^ "fn main() returns (r:I64) do return handle e:Fail[I64] in handle c:Reader[I64] in \
         get[c]()+1/0 with return x=>x get() resume k=>resume k(perform e.fail(7)) end with return \
         x=>x fail(code)=>code end end",
      Ok "7" );
    ( reader
      ^ "fn main() returns (r:I64) do return handle c:Reader[I64] in get[c]() with return x=>x \
         get() resume k=>resume k(handle e:Fail[I64] in perform e.fail(3) with return v=>v \
         fail(code)=>code+1 end) end end",
      Ok "4" );
    ( "fn pair[c:Reader[Nat]]() returns (r:(Nat,Nat)) effects {c} do return (perform \
       c.get(),perform c.get()) end fn main() returns (r:(Nat,Nat)) do buffer b:Nat capacity 2 do \
       return handle c:Reader[Nat] in pair[c]() with return x=>x get() resume k=>resume k(if \
       tryAppend(b,[7]) then bufferLength(b) else 0 end) end end end",
      Ok "(1,2)" );
    ( "fn get[c:Reader[Nat]]() returns (r:Nat) effects {c} do return perform c.get() end fn main() \
       returns (r:Nat) do buffer b:Nat capacity 0 do return handle c:Reader[Nat] in get[c]() with \
       return x=>x get() resume k=>resume k((bufferReserve(b,3),bufferCapacity(b)).1) end end end",
      Ok "3" );
    ( "fn clear[c:Reader[Unit]]() returns (r:Unit) effects {c} do return perform c.get() end fn \
       main() returns (r:Nat[3]) do var xs:Nat[3]=[3,7,11] borrow splitMut(xs,1) as (left,right) \
       do let applied=handle c:Reader[Unit] in clear[c]() with return x=>x get() resume k=>resume \
       k(fill(left,0)) end end return xs end",
      Ok "[0,7,11]" );
    ( "fn get[c:Reader[Nat[2]]]() returns (r:Nat[2]) effects {c} do return perform c.get() end fn \
       main() returns (r:Nat[2]) do return handle c:Reader[Bytes] in get[c]() with return x=>x \
       get() resume k=>resume k(iota(1)) end end",
      Error "ShapeMismatch" );
    ( "fn get[c:Reader[Bytes]]() returns (r:Bytes) effects {c} do return perform c.get() end fn \
       main() returns (r:Bytes) do return handle c:Reader[Nat[2]] in get[c]() with return x=>x \
       get() resume k=>resume k(compress([true,false],[3,7])) end end",
      Error "ShapeMismatch" );
    ( "fn stop[e:Fail[Bytes]]() returns (r:Nat) effects {e} do return perform e.fail(iota(1)) end \
       fn main() returns (r:Nat) do return handle e:Fail[Nat[2]] in stop[e]() with return x=>x \
       fail(bytes)=>size(bytes) end end",
      Error "ShapeMismatch" );
    ( reader
      ^ "fn main() returns (r:I64) do return handle c:Reader[I64] in get[c]() with return x=>x \
         get() resume k=>resume k(1/0) end end",
      Error "DivisionByZero" );
    ( "fn stop[e:Fail[I64]](x:I64) returns (r:I64) effects {e} do return perform e.fail(x) end fn \
       main() returns (r:I64) do return handle e:Fail[I64] in stop[e](1/0) with return x=>x \
       fail(code)=>code end end",
      Error "DivisionByZero" );
    ( reader
      ^ "fn main() returns (r:I64) do var sum:I64=0 var i:Nat=0 while i<10 do sum:=sum+(handle \
         c:Reader[I64] in get[c]() with return x=>x get() resume k=>resume k(sum+1) end) i:=i+1 \
         end return sum end",
      Ok "1023" );
    ( "fn get[c:Reader[Bytes]]() returns (r:Bytes) effects {c} do return perform c.get() end fn \
       main() returns (r:Bytes) do let n:Nat=2 return handle c:Reader[Nat[n]] in get[c]() with \
       return x=>x get() resume k=>resume k(compress([true,true,false],[3,7,11])) end end",
      Ok "[3,7]" );
    ( "fn get[c:Reader[Bytes]]() returns (r:Bytes) effects {c} do return perform c.get() end fn \
       main() returns (r:Bytes) do let n:Nat=2 return handle c:Reader[Nat[n]] in get[c]() with \
       return x=>x get() resume k=>resume k(compress([true,false],[3,7])) end end",
      Error "ShapeMismatch" );
    ( "fn get[n:Nat,c:Reader[Nat[n]]](xs:Nat[n]) returns (r:Nat[n]) effects {c} do return perform \
       c.get() end fn main() returns (r:Bytes) do return handle c:Reader[Bytes] in \
       get[c]([3,7,11]) with return x=>x get() resume k=>resume k(iota(2)) end end",
      Error "ShapeMismatch" );
    ( "fn stop[e:Fail[() -> Nat]](f:() -> Nat) returns (r:Nat) effects {e} do return perform \
       e.fail(f) end fn main() returns (r:Nat) do let xs:Nat[2]=[3,7] let callback=fn()=>xs[1] \
       return handle e:Fail[() -> Nat] in stop[e](callback) with return x=>x fail(f)=>f() end end",
      Ok "7" );
  ]

let rejected =
  [
    "fn get[c:Reader[I64]]() returns (r:I64) do return perform c.get() end";
    "fn get[c:Reader[I64]]() returns (r:I64) effects {other} do return 0 end";
    "fn get[c:Reader[I64]]() returns (r:I64) effects {c,c} do return 0 end";
    "fn get[c:State[I64]]() returns (r:I64) do return 0 end";
    "fn get[c:Reader[I64],c:Reader[I64]]() returns (r:I64) do return 0 end";
    "fn get[files:Reader[I64]]() returns (r:I64) do return 0 end";
    reader ^ "fn main() returns (r:I64) do return get() end";
    reader
    ^ "fn main() returns (r:I64) do return handle c:Fail[I64] in get[c]() with return x=>x \
       fail(code)=>code end end";
    reader ^ "fn forward[c:Reader[I64]]() returns (r:I64) do return get[c]() end";
    reader ^ "fn main() returns (r:I64) do let c=7 return get[c]() end";
    reader
    ^ "fn main() returns (r:I64) do return handle c:Reader[I64] in get[c+1]() with return x=>x \
       get() resume k=>resume k(7) end end";
    reader
    ^ "fn main() returns (r:I64) do return handle c:Reader[I64] in get[c,c]() with return x=>x \
       get() resume k=>resume k(7) end end";
    "fn leak[c:Reader[I64]]() returns (r:I64) do let alias=c return 0 end";
    "fn leak[c:Reader[I64]]() returns (r:Unit) do let f=fn()=>perform c.get() return () end";
    "fn bad[c:Reader[I64]]() returns (r:I64) effects {c} requires perform c.get()==7 do return 7 \
     end";
    "fn bad[c:Reader[I64]]() returns (r:I64) effects {c} ensures perform c.get()==7 do return 7 end";
    "fn main() returns (r:I64) do return handle files:Reader[I64] in perform files.get() with \
     return x=>x get() resume k=>resume k(7) end end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let p =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith (Printf.sprintf "effect case %d: %s" index (Diagnostic.render (at, message)))
      in
      let result = interpreted p in
      ensure (matches expected result)
        (Printf.sprintf "effect interpreter %d: %s" index (describe result));
      let result = native p in
      ensure (matches expected result)
        (Printf.sprintf "effect native %d: %s" index (describe result)))
    cases;
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source |> Prove.admit);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "effect rejection %d" index))
    rejected;
  let budget =
    checked
      "fn stop[e:Fail[Bytes]]() returns (r:Bytes) effects {e} do return perform e.fail(iota(3)) \
       end fn main() returns (r:Bytes) do return handle e:Fail[Bytes] in stop[e]() with return \
       x=>x fail(bytes)=>bytes end end"
    |> Prove.admit
  in
  for elements = 0 to 4 do
    let limits = { Interpret.default_limits with elements } in
    let expected = if elements < 3 then Error "ResourceExhausted" else Ok "[0,1,2]" in
    ensure
      (matches expected (interpreted ~limits budget))
      "abort payload interpreter allocation boundary";
    ensure (matches expected (native ~limits budget)) "abort payload native allocation boundary"
  done;
  let model =
    checked
      "fn difference[a:Reader[I64],b:Reader[I64]]() returns (r:I64) effects {a,b} do return \
       perform a.get()-perform b.get() end fn failAt[e:Fail[I64]](n:Nat,value:I64) returns (r:I64) \
       effects {e} do if n==0 then return perform e.fail(value) else return failAt[e](n-1,value) \
       end end fn requests(x:I64,y:I64) returns (r:I64) do return handle a:Reader[I64] in handle \
       b:Reader[I64] in difference[a,b]() with return z=>z get() resume k=>resume k(y) end with \
       return z=>z get() resume k=>resume k(x) end end fn errors(n:Nat,x:I64) returns (r:I64) do \
       return handle e:Fail[I64] in failAt[e](n,x) with return z=>z fail(code)=>code+1 end end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x454646; 2026; 12; 10 |] in
  for sample = 0 to 249 do
    let x = Random.State.int random 201 - 100 and y = Random.State.int random 201 - 100 in
    let integer n = Interpret.Num (Syntax.I64, Z.of_int n)
    and nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
    let check entry arguments expected =
      ensure
        (match Interpret.run model ~entry arguments with
        | Ok value -> Interpret.equal value (integer expected)
        | Error _ -> false)
        ("independent effect dispatch/unwind model: " ^ entry)
    in
    check "requests" [ integer x; integer y ] (x - y);
    check "errors" [ nat (sample mod 17); integer x ] (x + 1)
  done;
  let proof =
    checked
      "fn fixed[c:Reader[I64]]() returns (r:I64) effects {c} ensures r==7 do let ignored=perform \
       c.get() return 7 end"
  in
  let results = Prove.run proof in
  ensure (Prove.success results) "constant postcondition after effect request";
  let report = Prove.json proof results in
  ensure (Prove.replay proof report) "effect-interface proof replay";
  let stale =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-11" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay proof stale)) "old effect-interface rules replayed";
  let wrong =
    checked
      "fn ask[c:Reader[I64]]() returns (r:I64) effects {c} ensures r==7 do return perform c.get() \
       end"
  in
  ensure
    (not (Prove.success (Prove.run wrong)))
    "generic Reader request acquired an unproved value contract";
  with_file ".l" (fun file ->
      write file reader;
      List.iter
        (fun command ->
          let status, _, errors = execute "../bin/main.exe" [ command; file; "--entry"; "get" ] in
          ensure
            (status = Unix.WEXITED 1
            && String.ends_with ~suffix:"entry effect instances must be supplied by an L handler\n"
                 errors)
            "CLI effect entry bypassed host admission")
        [ "run"; "build" ]);
  let reclaim =
    checked
      "fn rejected[e:Fail[Nat]]() returns (r:Nat) effects {e} do region work do let xs=iota(20000) \
       return perform e.fail(size(xs)) end end fn main() returns (r:Nat) do var subtotal:Nat=0 var \
       i:Nat=0 while i<128 do subtotal:=subtotal+(handle e:Fail[Nat] in rejected[e]() with return \
       x=>x fail(count)=>count end) i:=i+1 end return subtotal end"
    |> Prove.admit
  in
  let limits = { Interpret.steps = 10_000_000; elements = 3_000_000 } in
  ensure (matches (Ok "2560000") (interpreted ~limits reclaim)) "repeated abort interpreter cleanup";
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~limits reclaim
        ~entry:"main";
      let status, output, errors =
        execute "/usr/bin/prlimit" [ "--as=67108864"; "--"; executable ]
      in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "2560000" && errors = "")
        ("abort must reclaim discarded native arenas: " ^ errors));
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
          let program = Prove.Admission.checked model in
          let projection = Facts.project program in
          Facts.run ~rules:"../analysis/analysis.dl" ~directory program;
          let owner name =
            (List.find
               (fun (symbol : Facts.symbol) -> symbol.category = "function" && symbol.name = name)
               projection.symbols)
              .id
          in
          let function_ name =
            List.find (fun fn -> fn.Core.source.name = name) (Core.functions program)
          in
          let rows name =
            read (Filename.concat directory (name ^ ".csv"))
            |> String.trim |> String.split_on_char '\n'
            |> List.filter (( <> ) "")
            |> List.sort compare
          in
          let requests = rows "MayRequest" in
          let expected =
            List.concat_map
              (fun name ->
                List.map
                  (fun (b : Core.binding) -> Printf.sprintf "%d\t%d" (owner name) b.uid)
                  (function_ name).instances)
              [ "difference"; "failAt" ]
            |> List.sort compare
          in
          ensure (requests = expected)
            "effect analysis failed formal-to-actual substitution or handler removal";
          ensure (List.length (rows "RequestAt") = 4) "effect analysis lost request call sites"));
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "configuration.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun file -> if Sys.file_exists file then Sys.remove file)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Configuration signature fn get[A,config:Reader[A]](fallback:A) returns (r:A) \
             effects {config} end fn get[B,settings:Reader[B]](value:B) returns (result:B) effects \
             {settings} do return perform settings.get() end";
          write application
            "import \"configuration.l\" as C fn main() returns (r:Nat[2]) do return handle \
             config:Reader[Nat[2]] in C::get[config]([0,0]) with return x=>x get() resume \
             k=>resume k([3,7]) end end";
          let load () = L_language.Modules.load ~file:application |> Elaborate.check in
          let program = load () |> Prove.admit in
          ensure
            (matches (Ok "[3,7]") (interpreted program))
            "module instance alpha-renaming interpreter";
          ensure (matches (Ok "[3,7]") (native program)) "module instance alpha-renaming native";
          let status, output, errors = execute "../bin/main.exe" [ "run"; application ] in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = "[3,7]" && errors = "")
            ("effect module CLI: " ^ errors);
          write library
            "module Configuration signature fn copy(files:Nat) returns (r:Nat) effects {files} end \
             fn copy(input:Nat) returns (r:Nat) effects {files} do return input end";
          write application
            "import \"configuration.l\" as C fn main() returns (r:Nat) effects {files} do return \
             C::copy(7) end";
          let program = load () |> Prove.admit in
          ensure
            (matches (Ok "7") (interpreted program))
            "external effect name survived value binder renaming";
          ensure (matches (Ok "7") (native program)) "native external effect interface renaming";
          write application
            "import \"configuration.l\" as C fn main() returns (r:Unit) do return () end";
          List.iter
            (fun source ->
              write library source;
              ensure
                (try
                   ignore (load ());
                   false
                 with Diagnostic.Error _ -> true)
                "effect module mismatched interface accepted")
            [
              "module Configuration signature fn get[c:Reader[Nat]]() returns (r:Nat) effects {c} \
               end fn get[c:Reader[I64]]() returns (r:Nat) effects {c} do return 0 end";
              "module Configuration signature fn get[c:Reader[Nat]]() returns (r:Nat) end fn \
               get[c:Reader[Nat]]() returns (r:Nat) effects {c} do return 0 end";
              "module Configuration record Hidden do value:Nat end signature fn \
               get[c:Reader[Hidden]]() returns (r:Unit) end fn get[c:Reader[Hidden]]() returns \
               (r:Unit) do return () end";
            ]));
  Printf.printf "%d effect-instance, identity, forwarding, unwind, and native checks passed\n"
    !checks
