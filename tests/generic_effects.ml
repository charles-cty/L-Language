open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read path =
  let input = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in input)
    (fun () -> really_input_string input (in_channel_length input))

let write path source =
  let output = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out output) (fun () -> output_string output source)

let with_file suffix action =
  let path = Temp.file "l-generic-effects-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let checked source = Elaborate.parse_and_check ~file:"generic-effects.l" source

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

let native ?(entry = "main") program =
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true program ~entry;
      match execute output [] with
      | Unix.WEXITED 0, value, "" -> Ok value
      | Unix.WEXITED 2, "", error -> Error error
      | _, value, error -> failwith ("generic effects native: " ^ value ^ error))

let interpreted ?(entry = "main") program =
  match Interpret.run program ~entry [] with
  | Ok value -> Ok (Interpret.display value)
  | Error error -> Error error.message

let good =
  [
    ( "effect Service[A,B,E] do query:A -> B resume tail_once stop:E -> Never resume never end \
       record Box[A] do value:A end type Option[A]=None|Some(A) fn \
       request[A,B,E,e:Service[A,B,E]](input:A) returns(r:B) effects {e} do return perform \
       e.query(input) end fn main() returns(r:Nat) do let x:Option[Box[Nat]]=handle \
       e:Service[String,Option[Box[Nat]],Bool] in request[e](\"request\") with return x=>x \
       stop(v)=>None query(v) resume k=>resume k(Some(Box{value=19})) end return match x with \
       None=>0 Some(box)=>box.value end end",
      "19" );
    ( "effect Query[A,B] do ask:A -> B resume tail_once end fn request[A,B,e:Query[A,B]](x:A) \
       returns(r:B) effects {e} do return perform e.ask(x) end fn main() returns(r:Nat[0]) do \
       return handle e:Query[Nat[0],Nat[0]] in request[e]([]) with return x=>x ask(v) resume \
       k=>resume k(v) end end",
      "[]" );
    ( "effect Query[A,B] do ask:A -> B resume tail_once end fn relay[A,B,e:Query[A,B]](value:A) \
       returns(r:B) effects {e} do return perform e.ask(value) end fn main() returns(r:Nat) do \
       return handle e:Query[(Nat,Nat),Nat] in relay[e]((19,7)) with return x=>x ask(v) resume \
       k=>resume k(v.0-v.1) end end",
      "12" );
    ( "effect Marker do get:Unit -> Nat resume tail_once end fn read[e:Marker]() returns(r:Nat) \
       effects {e} do return perform e.get() end fn main() returns(r:Nat) do return handle \
       e:Marker in read[e]()+read[e]() with return x=>x get() resume k=>resume k(19) end end",
      "38" );
    ( "effect Marker[] do get:Unit -> Nat resume tail_once end fn main() returns(r:Nat) do return \
       handle e:Marker[] in perform e.get() with return x=>x get() resume k=>resume k(7) end end",
      "7" );
    ( "effect Quit do stop:Unit -> Never resume never end fn main() returns(r:Nat) do return \
       handle e:Quit in perform e.stop() with return value=>0 stop()=>19 end end",
      "19" );
    ( "effect Mixed[A,B,E] do ask:A -> B resume tail_once stop:E -> Never resume never end fn \
       abort[A,B,E,e:Mixed[A,B,E]](payload:E) returns(r:B) effects {e} ensures false fails error:E \
       ensures true do return perform e.stop(payload) end fn main() returns(r:Nat) do return \
       handle e:Mixed[Bool,Nat,String] in abort[e](\"bad\") with return x=>0 ask(v) resume \
       k=>resume k(7) stop(error)=>if error==\"bad\" then 19 else 0 end end end",
      "19" );
    ( "effect Mixed[A,B,E] do ask:A -> B resume tail_once stop:E -> Never resume never end fn \
       abort[e:Mixed[Nat,String,Nat]](payload:Nat) returns(r:String) effects {e} ensures false \
       fails error:Nat ensures error==payload do return perform e.stop(payload) end fn main() \
       returns(r:Nat) ensures r==26 do return handle e:Mixed[Nat,String,Nat] in abort[e](19) with \
       return x=>0 stop(v)=>v+7 ask(v) resume k=>resume k(\"response\") end end",
      "26" );
    ( "effect Mix[A,B] do first:A -> B resume tail_once second:B -> A resume tail_once end fn \
       main() returns(r:Nat) do return handle outer:Mix[Nat,String] in handle \
       inner:Mix[String,Nat] in perform inner.first(perform outer.first(7)) with return x=>x \
       second(v) resume k=>resume k(\"unused\") first(v) resume k=>resume k(19) end with return \
       x=>x second(v) resume k=>resume k(23) first(v) resume k=>resume k(\"request\") end end",
      "19" );
    ( "effect Phantom[A,B] do get:Unit -> A resume tail_once end fn query[A,B,e:Phantom[A,B]]() \
       returns(r:A) effects {e} do return perform e.get() end fn main() returns(r:Nat) do return \
       handle e:Phantom[Nat,String] in query[e]() with return x=>x get() resume k=>resume k(23) \
       end end",
      "23" );
    ( "effect Query[A,B] do ask:A -> B resume tail_once end fn \
       request[n:Nat,e:Query[Nat[n],Nat[n]]] (input:Nat[n]) returns(r:Nat[n]) effects {e} do \
       return perform e.ask(input) end fn main() returns(r:Nat[2]) do return handle \
       e:Query[Nat[2],Nat[2]] in request[e]([19,7]) with return x=>x ask(v) resume k=>resume k(v) \
       end end",
      "[19,7]" );
    ( "effect Query[A,B,E] do ask:A -> B resume tail_once stop:E -> Never resume never end fn \
       abort[e:Query[Nat,String,Bytes]]() returns(r:String) effects {e} do region local do buffer \
       b:Nat capacity 2 do assert tryAppend(b,[19,7]) borrow bufferView(b) as view do return \
       perform e.stop(values(view)) end end end end fn main() returns(r:Bytes) do return handle \
       e:Query[Nat,String,Bytes] in abort[e]() with return x=>[] stop(v)=>v ask(v) resume \
       k=>resume k(\"response\") end end",
      "[19,7]" );
  ]

let bad =
  [
    "effect Query[A,B] do ask:A -> B resume tail_once end effect Other[A,B] do ask:A -> B resume \
     tail_once end fn request[e:Query[Nat,String]]() returns(r:String) effects {e} do return \
     perform e.ask(7) end fn main() returns(r:String) do return handle e:Other[Nat,String] in \
     request[e]() with return x=>x ask(v) resume k=>resume k(\"response\") end end";
    "effect Phantom[A,B,C] do get:Unit -> A resume tail_once end fn \
     get[e:Phantom[Nat,String,Bool]]() returns(r:Nat) effects {e} do return perform e.get() end fn \
     main() returns(r:Nat) do return handle e:Phantom[Nat,Bool,String] in get[e]() with return \
     x=>x get() resume k=>resume k(19) end end";
    "fn read[e:Reader[Nat,String]]() returns(r:Nat) effects {e} do return perform e.get() end";
    "fn main() returns(r:Nat) do return handle e:Reader in perform e.get() with return x=>x get() \
     resume k=>resume k(19) end end";
    "effect Duplicate[A,A] do get:Unit -> A resume tail_once end";
    "effect Wrong[A,Nat] do get:Unit -> A resume tail_once end";
    "effect Wrong[A,B] do get:C -> B resume tail_once end";
    "effect Wrong[A,B] do get:Unit -> B resume tail_once end fn main() returns(r:Nat) do return \
     handle e:Wrong[Nat] in perform e.get() with return x=>x get() resume k=>resume k(19) end end";
    "effect Wrong[A] do get:Unit -> A resume tail_once end fn main() returns(r:Nat) do return \
     handle e:Wrong[Nat,Nat] in perform e.get() with return x=>x get() resume k=>resume k(19) end \
     end";
    "effect Wrong do get:Unit -> Nat resume tail_once end fn read[e:Wrong[Nat]]() effects {e} do \
     perform e.get() end";
    "effect Query[A,B] do get:A -> B resume tail_once end fn relay[e:Query[Nat,String]](x:Nat) \
     returns(r:String) effects {e} do return perform e.get(x) end fn main() returns(r:Nat) do \
     return handle e:Query[String,Nat] in relay[e](7) with return x=>19 get(v) resume k=>resume \
     k(23) end end";
    "effect Phantom[A,B] do get:Unit -> A resume tail_once end fn get[e:Phantom[Nat,String]]() \
     returns(r:Nat) effects {e} do return perform e.get() end fn main() returns(r:Nat) do return \
     handle e:Phantom[Nat,Bool] in get[e]() with return x=>x get() resume k=>resume k(19) end end";
    "effect Reader[A,B] do get:Unit -> A resume tail_once end";
    "effect Fail do fail:Unit -> Never resume never end";
    "effect Query[A,B] do ask:A -> B resume tail_once end fn bad[A,B,e:Query[A,B]](x:A) \
     returns(r:B) effects {e} do return perform e.ask(true) end";
    "effect Query[A,B] do ask:A -> B resume tail_once end fn bad[e:Query[Nat,2]]() do return () end";
    "effect Phantom[A,B] do get:Unit -> A resume tail_once end fn \
     bad[e:Phantom[Nat,Reader[Nat]]]() do return () end";
    "effect Read[A,B] do get:Unit -> A resume tail_once put:B -> Unit resume tail_once end fn \
     use[e:Read[Nat,Nat]](b:borrow Buffer[Nat]) returns(r:Nat) effects {e} do return perform \
     e.get() end fn main() returns(r:Nat) do buffer b:Nat capacity 1 do return handle \
     e:Read[Nat,Nat] in use[e](b) with return x=>x get() resume k=>resume k(19) put(v) resume \
     k=>resume k(if bufferLength(b)>0 then () else () end) end end end";
  ]

let guards =
  [
    ( "effect Query[A,B] do ask:A -> B resume tail_once end fn main() returns(r:Nat) do let \
       short:Bytes=[7] return handle e:Query[Nat[2],Nat] in perform e.ask(short) with return x=>x \
       ask(v) resume k=>resume k(19) end end",
      "ShapeMismatch" );
    ( "effect Query[A,B] do ask:A -> B resume tail_once end fn main() returns(r:Nat[2]) do let \
       short:Bytes=[7] return handle e:Query[Nat,Nat[2]] in perform e.ask(0) with return x=>x \
       ask(v) resume k=>resume k(short) end end",
      "ShapeMismatch" );
    ( "effect Query[A,B,E] do ask:A -> B resume tail_once stop:E -> Never resume never end fn \
       main() returns(r:Nat) do let short:Bytes=[7] return handle e:Query[String,Nat,Nat[2]] in \
       perform e.stop(short) with return x=>0 stop(v)=>19 ask(v) resume k=>resume k(7) end end",
      "ShapeMismatch" );
  ]

let () =
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "generic effect type/protocol rejection %d" index))
    bad;
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source
        with Diagnostic.Error (_, message) ->
          failwith (Printf.sprintf "generic effect %d: %s" index message)
      in
      let report = Prove.run program in
      ensure (Prove.success report) (Printf.sprintf "generic effect proof %d" index);
      let admitted = Prove.admit program in
      ensure (interpreted admitted = Ok expected) "generic effect interpreter";
      ensure (native admitted = Ok expected) "generic effect sanitized native")
    good;
  List.iter
    (fun (source, error) ->
      let admitted = checked source |> Prove.admit in
      ensure (interpreted admitted = Error error) "generic effect interpreted shape guard";
      ensure (native admitted = Error error) "generic effect native shape guard")
    guards;
  List.iter
    (fun source ->
      ensure
        (not (Prove.success (Prove.run (checked source))))
        "generic effects established a false result or failure claim")
    [
      "effect Query[A,B,E] do ask:A -> B resume tail_once stop:E -> Never resume never end fn \
       abort[e:Query[String,Bool,Nat]]() returns(r:Bool) effects {e} ensures false fails error:Nat \
       ensures error==7 do return perform e.stop(19) end";
      "effect Query[A,B] do ask:A -> B resume tail_once end fn main() returns(r:Nat) ensures r==7 \
       do return handle e:Query[String,Nat] in perform e.ask(\"request\") with return x=>x ask(v) \
       resume k=>resume k(19) end end";
    ];
  let example = checked (read "../examples/generic_effects.l") in
  let report = Prove.run example in
  ensure (Prove.success report) "generic effect example proof";
  let record = Prove.json example report in
  ensure (Prove.replay example record) "generic effect replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-33" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example old)) "old generic effect evidence replayed";
  let open Yojson.Basic.Util in
  let interfaces = record |> member "effect_interfaces" |> to_list in
  ensure
    (List.exists
       (fun entry ->
         member "type_parameters" entry
         = `List [ `String "Request"; `String "Response"; `String "Error" ])
       interfaces)
    "generic effect parameters absent from report";
  ensure
    (List.exists (fun entry -> member "type_parameters" entry = `List []) interfaces)
    "nullary effect report";
  let admitted = Prove.admit example in
  ensure (native admitted = Ok "(19,\"response\")") "generic example native";
  ensure (interpreted admitted = Ok "(19,\"response\")") "generic example interpreter";
  let named =
    checked
      "effect Query[A,B,C] do get:A -> B resume tail_once end fn \
       query[e:Query[Nat,String,Bool]](x:Nat) returns(r:String) effects {e} do return perform \
       e.get(x) end"
  in
  let instance = List.hd (List.hd (Core.functions named)).Core.instances in
  ensure (Core.type_name instance.typ = "Query[Nat,String,Bool]") "ordered generic effect type name";
  let program =
    checked
      "effect Routes[A,B] do first:A -> B resume tail_once second:B -> A resume tail_once end fn \
       route(x:I64,y:I64) returns(r:I64) do return handle e:Routes[I64,I64] in perform \
       e.first(x)-perform e.second(y) with return value=>value second(v) resume k=>resume k(v*3) \
       first(v) resume k=>resume k(v+7) end end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x47454e45; 0x46464543 |] in
  for _sample = 1 to 320 do
    let x = Random.State.int random 201 - 100 and y = Random.State.int random 201 - 100 in
    let value n = Interpret.Num (Syntax.I64, Z.of_int n) in
    ensure
      (Interpret.run program ~entry:"route" [ value x; value y ] = Ok (value (x + 7 - (3 * y))))
      "independent generic operation routing model"
  done;
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "service.l"
      and main = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library; main ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Service export effect Query[A,B] do ask:A -> B resume tail_once end signature \
             fn query[A,B,e:Query[A,B]](value:A) returns(r:B) effects {e} end fn \
             query[X,Y,service:Query[X,Y]](input:X) returns(result:Y) effects {service} do return \
             perform service.ask(input) end";
          write main
            "import \"service.l\" as S fn main() returns(r:Nat) do return handle \
             e:S::Query[(Nat,Nat),Nat] in S::query[e]((19,7)) with return x=>x ask(v) resume \
             k=>resume k(v.0-v.1) end end";
          let program = L_language.Modules.load ~file:main |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "generic effect module proof";
          let projection = Facts.project program in
          List.iter
            (fun relation ->
              ensure
                (List.exists (fun (fact : Facts.fact) -> fact.relation = relation) projection.facts)
                ("generic effect relational " ^ relation))
            [ "InstanceParameter"; "InstanceActual"; "EffectRequest"; "Handler" ];
          let admitted = Prove.admit program in
          ensure (native admitted = Ok "12") "generic effect module native";
          ensure (interpreted admitted = Ok "12") "generic effect module interpreter";
          let status, _, _ = execute "../bin/main.exe" [ "prove"; main ] in
          ensure (status = Unix.WEXITED 0) "generic effect module CLI";
          let status, _, _ =
            execute "../bin/main.exe" [ "run"; main; "--entry"; "S::query"; "--arg"; "19" ]
          in
          ensure (status = Unix.WEXITED 1) "CLI supplied an implicit generic effect instance";
          List.iter
            (fun source ->
              write library source;
              ensure
                (try
                   ignore (L_language.Modules.load ~file:library |> Elaborate.check);
                   false
                 with Diagnostic.Error _ -> true)
                "private or misordered generic effect signature accepted")
            [
              "module Service record Secret do value:Nat end export effect Query[A,B] do ask:A -> \
               B resume tail_once hidden:Unit -> Secret resume tail_once end signature fn \
               query[A,B,e:Query[A,B]](x:A) returns(r:B) effects {e} end fn \
               query[A,B,e:Query[A,B]](x:A) returns(r:B) effects {e} do return perform e.ask(x) \
               end";
              "module Service export effect Query[A,B] do ask:A -> B resume tail_once end \
               signature fn query[A,B,e:Query[A,B]](x:A,y:B) returns(r:B) effects {e} end fn \
               query[A,B,e:Query[B,A]](x:A,y:B) returns(r:B) effects {e} do return y end";
            ];
          write library
            "module Service export effect Marker do get:Unit -> Nat resume tail_once end signature \
             fn query[e:Marker]() returns(r:Nat) effects {e} end fn query[marker:Marker]() \
             returns(r:Nat) effects {marker} do return perform marker.get() end";
          write main
            "import \"service.l\" as S fn main() returns(r:Nat) do return handle e:S::Marker in \
             S::query[e]() with return x=>x get() resume k=>resume k(19) end end";
          let admitted = L_language.Modules.load ~file:main |> Elaborate.check |> Prove.admit in
          ensure (native admitted = Ok "19") "nullary module native";
          ensure (interpreted admitted = Ok "19") "nullary module interpreter"));
  Printf.printf "%d generic effect, nominal, module, shape, and native checks passed\n" !checks
