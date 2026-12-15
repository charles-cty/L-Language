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

let checked source = Elaborate.parse_and_check ~file:"custom-effects.l" source

let with_file suffix action =
  let path = Temp.file "l-custom-effects-" suffix in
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

let native_outcome ?(limits = Interpret.default_limits) program =
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true ~limits program
        ~entry:"main";
      let status, value, error = execute output [] in
      match (status, value, error) with
      | Unix.WEXITED 0, value, "" -> Ok value
      | Unix.WEXITED 2, "", error -> Error error
      | _ -> failwith ("custom native: " ^ error))

let native program =
  match native_outcome program with Ok value -> value | Error error -> failwith error

let interpreted program =
  match Interpret.run program ~entry:"main" [] with
  | Ok value -> Interpret.display value
  | Error error -> failwith error.message

let good =
  [
    ( "effect Stop[E] do stop:E -> ! resume never end fun abort[e:Stop[Bytes]]() \
       => (r:Bytes) effects {e} do region scratch do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[19,7,23]) borrow bufferView(b) as view do return perform e.stop(values(view)) \
       end end end end fun main() => (r:Bytes) do return handle e:Stop[Bytes] in abort[e]() \
       with return value=>value stop(error)=>error end end",
      "[19,7,23]" );
    ( "effect Ask[A] do ask:A -> A resume tail_once end fun pair[a:Ask[Nat],b:Ask[Nat]](x:Nat) \
       => (r:Nat) effects {a,b} do return perform a.ask(x)+perform b.ask(x) end fun main() \
       => (r:Nat) do return handle first:Ask[Nat] in handle second:Ask[Nat] in \
       pair[first,second](2)+pair[first,first](3) with return x=>x ask(v) resume k=>resume k(v+10) \
       end with return x=>x ask(v) resume k=>resume k(v+1) end end",
      "23" );
    ( "effect Quit[A] do quit:() -> ! resume never end fun main() => (r:Nat) do return \
       handle e:Quit[Nat] in perform e.quit(()) with return x=>0 quit()=>19 end end",
      "19" );
    ( "effect Query[A] do query:() -> A resume tail_once end fun main() => (r:Nat) do return \
       handle s:Query[Nat] in perform s.query(()) with return x=>x query() resume k=>resume k(19) \
       end end",
      "19" );
    ( "effect Forward do forward:(fn(I64) -> I64) -> fn(I64) -> I64 resume tail_once end \
       fun main() => (r:I64) do let identity=fun(x:I64)=>x let f=handle e:Forward in \
       perform e.forward(identity) with return value=>value forward(g) resume k=>resume k(g) \
       end return f(7) end",
      "7" );
    ( "effect Ask[A] do ask:Nat -> A resume tail_once end fun main() => (r:Array[Nat,3]) do return \
       handle service:Ask[Array[Nat,3]] in perform service.ask(3) with return x=>x ask(n) resume \
       k=>resume k(iota(n)) end end",
      "[0,1,2]" );
    ( "effect Stop[E] do stop:E -> ! resume never end fun abort[e:Stop[Nat]](x:Nat) \
       => (r:!) effects {e} ensures false fails error:Nat ensures error==x do perform \
       e.stop(x) end fun main() => (r:Nat) ensures r==19 do return handle e:Stop[Nat] in \
       abort[e](19) with return value=>0 stop(error)=>error end end",
      "19" );
    ( "effect Stop[E] do stop:E -> ! resume never end fun abort[e:Stop[Nat]](b:borrow \
       Buffer[Nat],x:Nat) effects {e} requires bufferLength(b)<bufferCapacity(b) ensures false \
       fails error:Nat ensures error==x and bufferValues(b)==concat(old(bufferValues(b)),[x]) do \
       assert tryAppend(b,[x]) perform e.stop(x) end fun main() => (r:Bytes) do buffer b:Nat \
       capacity 1 do return handle e:Stop[Nat] in abort[e](b,19) with return value=>[] \
       stop(error)=>bufferValues(b) end end end",
      "[19]" );
    ( "effect Stop[E] do stop:E -> ! resume never end effect Ask[A] do ask:Nat -> A resume \
       tail_once end fun main() => (r:Nat) do return handle e:Stop[Nat] in handle s:Ask[Nat] in \
       perform s.ask(19)+100 with return x=>x ask(input) resume k=>resume k(perform e.stop(input)) \
       end with return x=>0 stop(error)=>error end end",
      "19" );
    ( "effect Ask[A] do ask:A -> A resume tail_once end fun get[e:Ask[Nat]](x:Nat) => (r:Nat) \
       effects {e} do return perform e.ask(x) end fun main() => (r:Nat) do var value:Nat=7 \
       return handle service:Ask[Nat] in (get[service](1)+get[service](3)) with return x=>x \
       ask(input) resume k=>resume k(value+input) end end",
      "18" );
    ( "effect Ask[A] do ask:Nat -> A resume tail_once end fun main() => (r:Nat) do buffer b:Nat \
       capacity 1 do assert tryAppend(b,[19]) return handle service:Ask[Nat] in perform \
       service.ask(0) with return x=>x ask(index) resume k=>resume k(bufferValues(b)[index]) end \
       end end",
      "19" );
    ( "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) ensures r==26 do \
       return handle service:Ask[Nat] in perform service.ask(19) with return x=>x ask(input) \
       resume k=>resume k(input+7) end end",
      "26" );
    ( "effect Ask[A] do ask:A -> Nat resume tail_once end fun main() => (r:Nat) do return \
       handle service:Ask[String] in perform service.ask(\"hello\") with return x=>x ask(input) \
       resume k=>resume k(19) end end",
      "19" );
    ( "effect Stop[E] do stop:E -> ! resume never end fun main() => (r:Nat) ensures r==20 \
       do return handle errors:Stop[Nat] in perform errors.stop(19) with return x=>0 \
       stop(error)=>error+1 end end",
      "20" );
    ( "effect Quit[A] do quit:() -> ! resume never end fun main() => (r:Nat) do return \
       handle errors:Quit[Nat] in perform errors.quit() with return x=>0 quit()=>19 end end",
      "19" );
    ( "effect Query[A] do query:() -> A resume tail_once end fun main() => (r:Nat) do return \
       handle service:Query[Nat] in perform service.query() with return x=>x query() resume \
       k=>resume k(19) end end",
      "19" );
    ( "effect Query[A] do query:() -> A resume tail_once end fun main() => (r:Nat) do return \
       handle service:Query[Nat] in perform service.query() with return x=>x query(input) resume \
       k=>resume k(if input==() then 19 else 7 end) end end",
      "19" );
    ( "effect Both[A] do both:(A,A) -> A resume tail_once end fun main() => (r:Nat) do return \
       handle service:Both[Nat] in perform service.both((19,7)) with return x=>x both(pair) resume \
       k=>resume k(pair.0-pair.1) end end",
      "12" );
    ( "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) do return handle \
       outer:Ask[Nat] in handle inner:Ask[Nat] in perform inner.ask(7) with return x=>x ask(input) \
       resume k=>resume k(perform outer.ask(input+2)) end with return x=>x ask(input) resume \
       k=>resume k(input*3) end end",
      "27" );
  ]

let bad =
  [
    "effect Nat[A] do ask:A -> A resume tail_once end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun read[e:Ask[Nat]](b:borrow Buffer[Nat]) \
     => (r:Nat) effects {e} do return perform e.ask(0) end fun main() => (r:Nat) do buffer \
     b:Nat capacity 1 do return handle s:Ask[Nat] in read[s](b) with return x=>x ask(v) resume \
     k=>resume k(bufferLength(b)) end end end";
    "effect Ask[A] do ask:() -> Nat resume tail_once end fun get[B,e:Ask[B]](x:B) => (r:Nat) \
     effects {e} do return perform e.ask() end fun main() => (r:Nat) do return handle \
     s:Ask[Nat] in get[s](true) with return x=>x ask() resume k=>resume k(19) end end";
    "effect Bad[A] do op:A -> A resume once end";
    "effect Bad[A] do op:A -> A resume never end";
    "effect Bad[A] do op:A -> ! resume tail_once end";
    "effect Bad[A] do op:Missing -> A resume tail_once end";
    "effect Bad[Nat] do op:() -> Nat resume tail_once end";
    "effect Ask[A] do ask:A -> A resume tail_once end effect Ask[B] do ask:B -> B resume tail_once \
     end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) do return handle \
     s:Ask[Nat] in perform s.ask(1) with return x=>x ask(v)=>v end end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) do return handle \
     s:Ask[Nat] in perform s.ask(1) with return x=>x ask(v) resume k=>resume wrong(v) end end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) do return handle \
     s:Ask[Nat] in perform s.ask(1) with return x=>x ask() resume k=>resume k(1) end end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) do return handle \
     s:Ask[Nat] in perform s.ask(1) with return x=>x other(v) resume k=>resume k(v) end end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) do return handle \
     s:Ask[Nat] in perform s.ask(true) with return x=>x ask(v) resume k=>resume k(v) end end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) do return handle \
     s:Ask[Nat] in perform s.ask(1) with return x=>x ask(v) resume k=>resume k(true) end end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun get[e:Ask[Nat]]() => (r:Nat) do \
     return perform e.ask(1) end";
    "effect Ask[A] do ask:A -> A resume tail_once end fun main() => (r:Nat) do return handle \
     s:Ask[Nat] in perform s.ask(1) with return x=>x ask(v) resume k=>resume k(perform s.ask(v)) \
     end end";
    "effect Stop[E] do stop:E -> ! resume never end fun main() => (r:Nat) do return handle \
     e:Stop[Nat] in perform e.stop(1) with return x=>0 stop(v) resume k=>resume k(v) end end";
  ]

let () =
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "invalid custom effect accepted %d" index))
    bad;
  List.iteri
    (fun index (source, expected) ->
      let program = checked source in
      let report = Prove.run program in
      ensure (Prove.success report)
        (Printf.sprintf "custom effect positive %d: %s" index
           (Yojson.Basic.to_string (Prove.json program report)));
      let program = Prove.admit program in
      ensure (interpreted program = expected) "custom interpreter";
      ensure (native program = expected) "custom sanitized native")
    good;
  let example = checked (read "../examples/custom_effects.l") in
  let report = Prove.run example in
  ensure (Prove.success report) "custom example proof";
  let record = Prove.json example report in
  ensure (Prove.replay example record) "custom report replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-28" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example old)) "old custom protocol replayed";
  let program = Prove.admit example in
  ensure (interpreted program = "27") "custom example interpreter";
  ensure (native program = "27") "custom example native";
  List.iter
    (fun (source, expected) ->
      let program = checked source |> Prove.admit in
      let outcome =
        match Interpret.run program ~entry:"main" [] with
        | Ok value -> Ok (Interpret.display value)
        | Error error -> Error error.message
      in
      ensure (outcome = Error expected) "custom interpreter shape/argument guard";
      ensure (native_outcome program = Error expected) "custom native shape/argument guard")
    [
      ( "effect Ask[A] do ask:Nat -> A resume tail_once end fun main() => (r:Array[Nat,2]) do let \
         bad:Bytes=[7] return handle s:Ask[Array[Nat,2]] in perform s.ask(0) with return x=>x ask(v) \
         resume k=>resume k(bad) end end",
        "ShapeMismatch" );
      ( "effect Ask[A] do ask:A -> Nat resume tail_once end fun main() => (r:Nat) do let \
         bad:Bytes=[7] return handle s:Ask[Array[Nat,2]] in perform s.ask(bad) with return x=>x ask(v) \
         resume k=>resume k(19) end end",
        "ShapeMismatch" );
      ( "effect Ask[A] do ask:Nat -> A resume tail_once end fun main() => (r:Nat) do let \
         values:Array[Nat,0]=[] return handle s:Ask[Nat] in perform s.ask(values[0]) with return x=>x \
         ask(v) resume k=>resume k(19) end end",
        "BoundsError" );
    ];
  let model =
    checked
      "effect Ask[A] do ask:A -> A resume tail_once end fun route(x:I64,y:I64) => (r:I64) do \
       return handle s:Ask[I64] in perform s.ask(x)-perform s.ask(y) with return value=>value \
       ask(input) resume k=>resume k(input*3+2) end end fun nested(x:I64,y:I64) => (r:I64) do \
       return handle outer:Ask[I64] in handle inner:Ask[I64] in perform inner.ask(x) with return \
       value=>value ask(input) resume k=>resume k(perform outer.ask(input+y)) end with return \
       value=>value ask(input) resume k=>resume k(input*3+2) end end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x45464645; 0x435453 |] in
  for _sample = 1 to 240 do
    let x = Random.State.int random 201 - 100 and y = Random.State.int random 201 - 100 in
    let value n = Interpret.Num (Syntax.I64, Z.of_int n) in
    List.iter
      (fun (entry, expected) ->
        ensure
          (Interpret.run model ~entry [ value x; value y ] = Ok (value expected))
          "independent custom request routing model")
      [ ("route", 3 * (x - y)); ("nested", (3 * (x + y)) + 2) ]
  done;
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "service.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Service export effect Ask[A] do ask:A -> A resume tail_once end signature fun \
             query[e:Ask[Nat]](value:Nat) => (r:Nat) effects {e} end fun \
             query[service:Ask[Nat]](input:Nat) => (result:Nat) effects {service} do return \
             perform service.ask(input) end";
          write application
            "import \"service.l\" as S fun main() => (r:Nat) do return handle \
             service:S::Ask[Nat] in S::query[service](19) with return x=>x ask(value) resume \
             k=>resume k(value+7) end end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          let projection = Facts.project program in
          List.iter
            (fun relation ->
              ensure
                (List.exists (fun (fact : Facts.fact) -> fact.relation = relation) projection.facts)
                ("custom relational " ^ relation))
            [ "InstanceParameter"; "InstanceActual"; "EffectRequest"; "Handler" ];
          let program = Prove.admit program in
          ensure (interpreted program = "26") "custom module interpreter";
          ensure (native program = "26") "custom module native";
          let status, _, _ = execute "../bin/main.exe" [ "prove"; application ] in
          ensure (status = Unix.WEXITED 0) "custom module CLI proof";
          List.iter
            (fun source ->
              write library source;
              ensure
                (try
                   ignore (L_language.Modules.load ~file:application |> Elaborate.check);
                   false
                 with Diagnostic.Error _ -> true)
                "private or mismatched custom effect interface accepted")
            [
              "module Service effect Ask[A] do ask:A -> A resume tail_once end signature fun \
               query[e:Ask[Nat]](x:Nat) => (r:Nat) effects {e} end fun query[e:Ask[Nat]](x:Nat) \
               => (r:Nat) effects {e} do return perform e.ask(x) end";
              "module Service export effect Ask[A] do ask:A -> A resume tail_once end effect \
               Other[A] do ask:A -> A resume tail_once end signature fun query[e:Ask[Nat]](x:Nat) \
               => (r:Nat) effects {e} end fun query[e:Other[Nat]](x:Nat) => (r:Nat) effects \
               {e} do return perform e.ask(x) end";
              "module Service record Secret do value:Nat end export effect Ask[A] do ask:Secret -> \
               A resume tail_once end signature fun query[e:Ask[Nat]](x:Nat) => (r:Nat) effects \
               {e} end fun query[e:Ask[Nat]](x:Nat) => (r:Nat) effects {e} do return x end";
            ]));
  Printf.printf "%d custom effect, request, protocol, and native checks passed\n" !checks
