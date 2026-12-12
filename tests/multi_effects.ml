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

let checked source = Elaborate.parse_and_check ~file:"multi-effects.l" source

let with_file suffix action =
  let path = Temp.file "l-multi-effects-" suffix in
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

let native_outcome program =
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true program ~entry:"main";
      let status, value, error = execute output [] in
      match (status, value, error) with
      | Unix.WEXITED 0, value, "" -> Ok value
      | Unix.WEXITED 2, "", error -> Error error
      | _ -> failwith ("multi native: " ^ error))

let native program =
  match native_outcome program with Ok value -> value | Error error -> failwith error

let interpreted program =
  match Interpret.run program ~entry:"main" [] with
  | Ok value -> Interpret.display value
  | Error error -> failwith error.message

let good =
  [
    ( {|effect Mix[A] do ask:A -> A resume tail_once stop:A -> Never resume never end
fn forward[e:Mix[Nat]](s:borrow MutSlice[Nat]) returns(r:Nat) effects {e} do
    region tmp do
        fill(s,perform e.ask(6))
        return perform e.stop(11)
    end
end
fn main() returns(r:(Nat,Bytes)) do
    var xs:Nat[3]=[2,3,5]
    var result:Nat=0
    borrow splitMut(xs,2) as (left,right) do
        result:=handle e:Mix[Nat] in forward[e](left)+100 with
            return v=>v+1000
            ask(x) resume k=>resume k(x+1)
            stop(v)=>v+1
        end
        fill(right,19)
    end
    return (result,xs)
end
|},
      "(12,[7,7,19])" );
    ( "effect Exit[A] do numeric:A -> Never resume never textual:String -> Never resume never end \
       fn choose[e:Exit[Nat]](flag:Bool) returns(r:Nat) effects {e} ensures false fails number:Nat \
       ensures number==19 fails text:String ensures text==\"bad\" do return if flag then perform \
       e.numeric(19) else perform e.textual(\"bad\") end end fn main() returns(r:(Nat,Nat)) do let \
       a:Nat=handle e:Exit[Nat] in choose[e](true) with return x=>0 textual(v)=>if v==\"bad\" then \
       23 else 0 end numeric(v)=>v+7 end let b:Nat=handle e:Exit[Nat] in choose[e](false) with \
       return x=>0 numeric(v)=>v+7 textual(v)=>if v==\"bad\" then 23 else 0 end end return (a,b) \
       end",
      "(26,23)" );
    ( "effect Shapes[A] do first:Unit -> Nat resume tail_once second:A -> Nat resume tail_once end \
       fn main() returns(r:Nat) do return handle s:Shapes[Nat[2]] in perform s.second([7,19]) with \
       return x=>x second(v) resume k=>resume k(v[1]-v[0]) first() resume k=>resume k(99) end end",
      "12" );
    ( "effect State[A] do get:Unit -> A resume tail_once put:A -> Unit resume tail_once end fn \
       main() returns(r:(Nat,Bytes)) do buffer b:Nat capacity 1 do assert tryAppend(b,[7]) borrow \
       bufferView(b) as view do let observed:Nat=handle s:State[Nat] in (perform s.put(19),perform \
       s.get()).1 with return x=>x put(v) resume k=>resume k(viewWrite(view,0,v)) get() resume \
       k=>resume k(view[0]) end return (observed,values(view)) end end end",
      "(19,[19])" );
    ( "effect Mixed[A] do ask:A -> A resume tail_once stop:A -> Never resume never end fn \
       forward[s:Mixed[Bytes]]() returns(r:Bytes) effects {s} do region scratch do buffer b:Nat \
       capacity 3 do assert tryAppend(b,[19,7,23]) borrow bufferView(b) as view do return perform \
       s.stop(values(view)) end end end end fn main() returns(r:Bytes) do return handle \
       s:Mixed[Bytes] in forward[s]() with return x=>x stop(v)=>v ask(v) resume k=>resume k(v) end \
       end",
      "[19,7,23]" );
    ( "effect Mixed[A] do value:A -> A resume tail_once stop:A -> Never resume never end fn \
       sum[a:Mixed[Nat],b:Mixed[Nat]](x:Nat) returns(r:Nat) effects {a,b} do return perform \
       a.value(x)+perform b.value(x) end fn main() returns(r:Nat) do return handle a:Mixed[Nat] in \
       handle b:Mixed[Nat] in sum[a,b](2)+sum[a,a](3) with return x=>x value(v) resume k=>resume \
       k(v+10) stop(v)=>v end with return x=>x stop(v)=>v value(v) resume k=>resume k(v+1) end end",
      "23" );
    ( "effect Mixed[A] do get:Unit -> A resume tail_once first:A -> Never resume never second:A -> \
       Never resume never end fn abort[s:Mixed[Nat]]() returns(r:Nat) effects {s} do return \
       perform s.second(19) end fn main() returns(r:Nat) do return handle s:Mixed[Nat] in \
       abort[s]()+100 with return x=>0 second(v)=>v+3 first(v)=>v+7 get() resume k=>resume k(23) \
       end end",
      "22" );
    ( "effect State[A] do get:Unit -> A resume tail_once put:A -> Unit resume tail_once end fn \
       change[s:State[Nat]](x:Nat) returns(r:Nat) effects {s} do let saved=perform s.get() perform \
       s.put(x) return saved+perform s.get() end fn main() returns(r:Nat) do return handle \
       s:State[Nat] in change[s](7) with return x=>x put(v) resume k=>resume k(()) get() resume \
       k=>resume k(19) end end",
      "38" );
    ( "effect Choice[A] do left:A -> Never resume never right:A -> Never resume never end fn \
       choose[e:Choice[Nat]](x:Nat) returns(r:Nat) effects {e} ensures false fails error:Nat \
       ensures error==x do return if x>0 then perform e.left(x) else perform e.right(x) end end fn \
       main() returns(r:(Nat,Nat)) do let a:Nat=handle e:Choice[Nat] in choose[e](7) with return \
       x=>0 right(v)=>v+200 left(v)=>v+100 end let b:Nat=handle e:Choice[Nat] in choose[e](0) with \
       return x=>0 left(v)=>v+100 right(v)=>v+200 end return (a,b) end",
      "(107,200)" );
    ( "effect Mixed[A] do get:Unit -> A resume tail_once stop:A -> Never resume never end fn \
       request[s:Mixed[Nat]](x:Nat) returns(r:Nat) effects {s} do let saved=perform s.get() return \
       perform s.stop(saved+x) end fn main() returns(r:Nat) do return handle s:Mixed[Nat] in \
       request[s](7) with return x=>0 get() resume k=>resume k(19) stop(v)=>v+1 end end",
      "27" );
    ( "effect Query[A] do ask:A -> A resume tail_once stop:A -> Never resume never end fn main() \
       returns(r:Nat) do return handle outer:Query[Nat] in handle inner:Query[Nat] in perform \
       inner.ask(7)+100 with return x=>x ask(v) resume k=>resume k(perform outer.stop(v)) \
       stop(v)=>v+1 end with return x=>x stop(v)=>v+3 ask(v) resume k=>resume k(v+2) end end",
      "10" );
    ( "effect Mixed[A] do get:Unit -> A resume tail_once stop:A -> Never resume never end fn \
       abort[e:Mixed[Nat]](b:borrow Buffer[Nat],x:Nat) effects {e} requires \
       bufferLength(b)<bufferCapacity(b) ensures false fails error:Nat ensures error==x and \
       bufferValues(b)==concat(old(bufferValues(b)),[x]) do assert tryAppend(b,[x]) perform \
       e.stop(x) end fn main() returns(r:Bytes) do buffer b:Nat capacity 1 do return handle \
       e:Mixed[Nat] in abort[e](b,19) with return value=>[] get() resume k=>resume k(7) \
       stop(error)=>bufferValues(b) end end end",
      "[19]" );
    ( "effect Types[A] do text:A -> Nat resume tail_once number:Nat -> A resume tail_once end fn \
       main() returns(r:String) do return handle s:Types[String] in perform s.number(perform \
       s.text(\"request\")) with return value=>value text(value) resume k=>resume k(19) \
       number(value) resume k=>resume k(\"response\") end end",
      "\"response\"" );
  ]

let bad =
  [
    "effect Mixed[A] do get:Unit -> A resume tail_once stop:A -> Never resume never end fn main() \
     returns(r:Nat) do return handle s:Mixed[Nat] in perform s.get() with return x=>x get() resume \
     k=>resume k(19) stop(v) resume k=>resume k(v) end end";
    "effect State[A] do get:Unit -> A resume tail_once put:A -> Unit resume tail_once end fn \
     main() returns(r:Nat) do return handle s:State[Nat] in perform s.get() with return x=>x get() \
     resume k=>resume k(19) put(v) resume k=>resume k(v) end end";
    "effect State[A] do get:Unit -> A resume tail_once get:A -> Unit resume tail_once end";
    "effect Empty[A] do end";
    "effect State[A] do get:Unit -> A resume tail_once put:A -> Unit resume tail_once end fn \
     main() returns(r:Nat) do return handle s:State[Nat] in perform s.get() with return x=>x get() \
     resume k=>resume k(19) end end";
    "effect State[A] do get:Unit -> A resume tail_once put:A -> Unit resume tail_once end fn \
     main() returns(r:Nat) do return handle s:State[Nat] in perform s.get() with return x=>x get() \
     resume k=>resume k(19) get() resume k=>resume k(7) end end";
    "effect Mixed[A] do get:Unit -> A resume tail_once stop:A -> Never resume never end fn main() \
     returns(r:Nat) do return handle s:Mixed[Nat] in perform s.get() with return x=>x get()=>19 \
     stop(v)=>v end end";
    "effect State[A] do get:Unit -> A resume tail_once put:A -> Unit resume tail_once end fn \
     use[s:State[Nat]](b:borrow Buffer[Nat]) returns(r:Nat) effects {s} do return perform s.get() \
     end fn main() returns(r:Nat) do buffer b:Nat capacity 1 do return handle s:State[Nat] in \
     use[s](b) with return x=>x get() resume k=>resume k(19) put(v) resume k=>resume k(if \
     bufferLength(b)>0 then () else () end) end end end";
  ]

let () =
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "invalid multi-operation protocol %d" index))
    bad;
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source
        with Diagnostic.Error (_, message) ->
          failwith (Printf.sprintf "multi positive %d: %s" index message)
      in
      let report = Prove.run program in
      ensure (Prove.success report)
        (Printf.sprintf "multi positive %d: %s" index
           (Yojson.Basic.to_string (Prove.json program report)));
      let program = Prove.admit program in
      ensure (interpreted program = expected) "multi interpreter";
      ensure (native program = expected) "multi sanitized native")
    good;
  let program = checked (read "../examples/multi_effects.l") in
  let report = Prove.run program in
  ensure (Prove.success report) "multi example proof";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "multi replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-29" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program old)) "old single-operation evidence replayed";
  let program = Prove.admit program in
  ensure (interpreted program = "27") "multi example interpreter";
  ensure (native program = "27") "multi example native";
  List.iter
    (fun (source, expected) ->
      let program = checked source |> Prove.admit in
      let outcome =
        match Interpret.run program ~entry:"main" [] with
        | Ok value -> Ok (Interpret.display value)
        | Error error -> Error error.message
      in
      ensure (outcome = Error expected) "secondary operation interpreter guard";
      ensure (native_outcome program = Error expected) "secondary operation native guard")
    [
      ( "effect Shapes[A] do first:Unit -> Nat resume tail_once second:A -> Nat resume tail_once \
         end fn main() returns(r:Nat) do let short:Bytes=[7] return handle s:Shapes[Nat[2]] in \
         perform s.second(short) with return x=>x second(v) resume k=>resume k(19) first() resume \
         k=>resume k(99) end end",
        "ShapeMismatch" );
      ( "effect Shapes[A] do first:Unit -> Nat resume tail_once second:Nat -> A resume tail_once \
         end fn main() returns(r:Nat[2]) do let short:Bytes=[7] return handle s:Shapes[Nat[2]] in \
         perform s.second(0) with return x=>x second(v) resume k=>resume k(short) first() resume \
         k=>resume k(99) end end",
        "ShapeMismatch" );
      ( "effect Shapes[A] do first:Unit -> Nat resume tail_once second:Nat -> A resume tail_once \
         end fn main() returns(r:Nat[2]) do let short:Bytes=[7] let empty:Nat[0]=[] return handle \
         s:Shapes[Nat[2]] in perform s.second(empty[0]) with return x=>x second(v) resume \
         k=>resume k(short) first() resume k=>resume k(99) end end",
        "BoundsError" );
      ( "effect Shapes[A] do first:Unit -> Nat resume tail_once second:A -> Never resume never end \
         fn main() returns(r:Nat) do let short:Bytes=[7] return handle s:Shapes[Nat[2]] in perform \
         s.second(short) with return x=>0 second(v)=>19 first() resume k=>resume k(99) end end",
        "ShapeMismatch" );
    ];
  List.iter
    (fun source ->
      ensure
        (not (Prove.success (Prove.run (checked source))))
        "operation confusion established a false contract")
    [
      "effect Routes[A] do add:A -> A resume tail_once multiply:A -> A resume tail_once end fn \
       main() returns(r:Nat) ensures r==26 do return handle s:Routes[Nat] in perform \
       s.multiply(19) with return x=>x multiply(v) resume k=>resume k(v*3) add(v) resume k=>resume \
       k(v+7) end end";
      "effect Routes[A] do first:A -> Never resume never second:A -> Never resume never end fn \
       abort[e:Routes[Nat]]() returns(r:Nat) effects {e} ensures false fails error:Nat ensures \
       error==19 do return perform e.second(19) end fn main() returns(r:Nat) ensures r==26 do \
       return handle s:Routes[Nat] in abort[s]() with return x=>0 second(v)=>v+3 first(v)=>v+7 end \
       end";
      "effect Routes[A] do first:A -> Never resume never second:A -> Never resume never end fn \
       abort[e:Routes[Nat]]() returns(r:Nat) effects {e} ensures false fails error:Nat ensures \
       error==7 do return perform e.second(19) end";
    ];
  let model =
    checked
      "effect Routes[A] do add:A -> A resume tail_once multiply:A -> A resume tail_once end fn \
       route(x:I64,y:I64) returns(r:I64) do return handle s:Routes[I64] in perform \
       s.add(x)-perform s.multiply(y) with return value=>value multiply(v) resume k=>resume k(v*3) \
       add(v) resume k=>resume k(v+7) end end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x4d554c54; 0x494f5053 |] in
  for _sample = 1 to 320 do
    let x = Random.State.int random 201 - 100 and y = Random.State.int random 201 - 100 in
    let value n = Interpret.Num (Syntax.I64, Z.of_int n) in
    ensure
      (Interpret.run model ~entry:"route" [ value x; value y ] = Ok (value (x + 7 - (3 * y))))
      "independent asymmetric multi-operation routing model"
  done;
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "service.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          Array.iter
            (fun name -> Sys.remove (Filename.concat directory name))
            (Sys.readdir directory);
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Service export effect Mixed[A] do get:Unit -> A resume tail_once adjust:A -> A \
             resume tail_once stop:A -> Never resume never end signature fn \
             query[e:Mixed[Nat]](value:Nat) returns(r:Nat) effects {e} end fn \
             query[service:Mixed[Nat]](input:Nat) returns(result:Nat) effects {service} do let \
             initial=perform service.get() let changed=perform service.adjust(initial+input) \
             return perform service.stop(changed) end";
          write application
            "import \"service.l\" as S fn base() returns(r:Nat) do return 19 end fn \
             adjust(value:Nat) returns(r:Nat) do return value*3 end fn finish(value:Nat) \
             returns(r:Nat) do return value+1 end fn main() returns(r:Nat) do return handle \
             service:S::Mixed[Nat] in S::query[service](7) with return x=>x stop(v)=>finish(v) \
             adjust(v) resume k=>resume k(adjust(v)) get() resume k=>resume k(base()) end end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          let projection = Facts.project program in
          let requests =
            List.filter
              (fun (fact : Facts.fact) -> fact.relation = "EffectRequest")
              projection.facts
          in
          ensure (List.length requests = 1) "requests summarized by function and instance";
          let function_id name =
            List.find
              (fun (symbol : Facts.symbol) -> symbol.category = "function" && symbol.name = name)
              projection.symbols
            |> fun symbol -> symbol.id
          in
          List.iter
            (fun name ->
              let callee = function_id name in
              ensure
                (List.exists
                   (fun (fact : Facts.fact) ->
                     fact.relation = "DirectCall"
                     && match fact.fields with [ _; _; target ] -> target = callee | _ -> false)
                   projection.facts)
                ("handler clause call projection: " ^ name))
            [ "base"; "adjust"; "finish" ];
          List.iter
            (fun relation ->
              ensure
                (List.exists (fun (fact : Facts.fact) -> fact.relation = relation) projection.facts)
                ("multi relational " ^ relation))
            [ "InstanceParameter"; "InstanceActual"; "Handler" ];
          Facts.run ~rules:"../analysis/analysis.dl" ~directory program;
          let requests = read (Filename.concat directory "MayRequest.csv") in
          let main = string_of_int (function_id "main") in
          ensure
            (not
               (List.exists
                  (fun row -> List.hd (String.split_on_char '\t' row) = main)
                  (String.split_on_char '\n' requests)))
            "handled module instance escaped in Souffle summary";
          ensure
            (String.trim (read (Filename.concat directory "RequestAt.csv")) <> "")
            "module requests not substituted at calls";
          let program = Prove.admit program in
          ensure (interpreted program = "79") "multi module interpreter";
          ensure (native program = "79") "multi module native";
          let status, _, _ = execute "../bin/main.exe" [ "prove"; application ] in
          ensure (status = Unix.WEXITED 0) "multi module CLI proof";
          List.iter
            (fun source ->
              write library source;
              ensure
                (try
                   ignore (L_language.Modules.load ~file:application |> Elaborate.check);
                   false
                 with Diagnostic.Error _ -> true)
                "private secondary operation type or family accepted")
            [
              "module Service effect Mixed[A] do get:Unit -> A resume tail_once stop:A -> Never \
               resume never end signature fn query[e:Mixed[Nat]](x:Nat) returns(r:Nat) effects {e} \
               end fn query[e:Mixed[Nat]](x:Nat) returns(r:Nat) effects {e} do return x end";
              "module Service record Secret do value:Nat end export effect Mixed[A] do get:Unit -> \
               A resume tail_once stop:Secret -> Never resume never end signature fn \
               query[e:Mixed[Nat]](x:Nat) returns(r:Nat) effects {e} end fn \
               query[e:Mixed[Nat]](x:Nat) returns(r:Nat) effects {e} do return x end";
              "module Service record Secret do value:Nat end export effect Mixed[A] do get:Unit -> \
               A resume tail_once hidden:Unit -> Secret resume tail_once end signature fn \
               query[e:Mixed[Nat]](x:Nat) returns(r:Nat) effects {e} end fn \
               query[e:Mixed[Nat]](x:Nat) returns(r:Nat) effects {e} do return x end";
            ]));
  with_file ".l" (fun path ->
      write path (read "../examples/multi_effects.l");
      let status, _, _ = execute "../bin/main.exe" [ "prove"; path ] in
      ensure (status = Unix.WEXITED 0) "multi CLI prove");
  Printf.printf "%d multi-operation effect, protocol, state, and native checks passed\n" !checks
