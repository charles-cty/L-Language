open L_language
open Harness

let checked = parse_and_check ~file:"custom-effects.l"
let native_outcome = native
let native program = unwrap (native_outcome program)
let interpreted program = unwrap (Harness.interpreted program)

let () =
  let protocol =
    {|effect Input do
        read: Nat -> Bytes
            requires (count) count > 0
            resumes (count, bytes) size(bytes) == count
            modifies {}
      end
      fun readOne[e:Input]() => (out:Bytes)
          effects {e} on e.read(count) ensures count==1
          ensures size(out)==1
      do return perform e.read(1) end
    |}
  in
  let main response =
    protocol
    ^ {|fun main() => (r:Nat) do
      return handle e:Input in do
        let bytes=readOne[e]()
        bytes[0]
      end
      with return value=>value read(count)=>|}
    ^ response ^ " end end"
  in
  let source = main "resume([7])" in
  let program = checked source in
  ensure (Prove.success (Prove.run program)) "operation contract proof";
  let admitted = Prove.admit program in
  ensure (interpreted admitted = "7" && native admitted = "7") "operation contract execution";
  ensure
    (rejects (fun () -> Prove.admit (checked (main "resume([])"))))
    "an invalid response was admitted";
  ensure
    (rejects (fun () ->
         Prove.admit
           (checked
              (protocol
             ^ "fun invalid[e:Input]() => (r:Bytes) effects {e} do return perform e.read(0) end"))))
    "an invalid request was admitted";
  let discarded = checked (main "9") |> Prove.admit in
  ensure (interpreted discarded = "9") "a discarded continuation required a response";
  let non_tail =
    protocol
    ^ {|fun main() => (r:Nat) ensures r==1 do
      return handle e:Input in readOne[e]() with
        return value=>size(value) read(count)=>resume([7])+1
      end
    end|}
  in
  ensure
    (not (Prove.success (Prove.run (checked non_tail))))
    "an abstract non-tail resume lost the handler's subsequent computation";
  let latent =
    protocol
    ^ {|fun main() => (r:Nat) do
      return handle e:Input in do
        let unused = fun()=>perform e.read(0)
        7
      end with return value=>value read(count)=>resume([7]) end
    end|}
  in
  ensure
    (rejects (fun () -> Prove.admit (checked latent)))
    "a latent request bypassed its operation contract";
  let borrowed =
    {|effect Edit do
        clear: borrow Buffer[Nat] -> ()
          requires (b) bufferLength(b)>0
          resumes (b, result) bufferLength(b)==0 and bufferCapacity(b)==old(bufferCapacity(b))
          modifies {request}
      end
      fun main() => (out:Nat) effects {} ensures out==8 do
        buffer b:Nat capacity 1 do
          buffer other:Nat capacity 1 do
            assert tryAppend(b,[7])
            assert tryAppend(other,[8])
            handle e:Edit in perform e.clear(b) with
              return value=>value clear(view)=>resume(bufferTruncate(view,0))
            end
            assert bufferLength(b)==0
            return bufferValues(other)[0]
          end
        end
      end|}
  in
  let program = checked borrowed in
  ensure (Prove.success (Prove.run program)) "borrowed response and frame proof";
  let admitted = Prove.admit program in
  ensure (interpreted admitted = "8" && native admitted = "8") "borrowed response and frame"

let good =
  [
    ( "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask() with return x=>x ask() =>resume(19) end end",
      "19" );
    ( "effect Stop do stop:Nat -> ! end fun main() => (r:Nat) do return handle e:Stop in perform \
       e.stop(19) with return x=>x stop(n)=>n+1 end end",
      "20" );
    ( "effect Stop[E] do stop:E -> ! end fun abort[e:Stop[Bytes]]() => (r:Bytes) effects {e} do \
       region scratch do buffer b:Nat capacity 3 do assert tryAppend(b,[19,7,23]) borrow \
       bufferView(b) as view do return perform e.stop(values(view)) end end end end fun main() => \
       (r:Bytes) do return handle e:Stop[Bytes] in abort[e]() with return value=>value \
       stop(error)=>error end end",
      "[19,7,23]" );
    ( "effect Ask[A] do ask:A -> A end fun pair[a:Ask[Nat],b:Ask[Nat]](x:Nat) => (r:Nat) effects \
       {a,b} do return perform a.ask(x)+perform b.ask(x) end fun main() => (r:Nat) do return \
       handle first:Ask[Nat] in handle second:Ask[Nat] in \
       pair[first,second](2)+pair[first,first](3) with return x=>x ask(v) =>resume(v+10) end with \
       return x=>x ask(v) =>resume(v+1) end end",
      "23" );
    ( "effect Quit[A] do quit:() -> ! end fun main() => (r:Nat) do return handle e:Quit[Nat] in \
       perform e.quit(()) with return x=>0 quit()=>19 end end",
      "19" );
    ( "effect Query[A] do query:() -> A end fun main() => (r:Nat) do return handle s:Query[Nat] in \
       perform s.query(()) with return x=>x query() =>resume(19) end end",
      "19" );
    ( "effect Forward do forward:(fn(I64) -> I64) -> fn(I64) -> I64 end fun main() => (r:I64) do \
       let identity=fun(x:I64)=>x let f=handle e:Forward in perform e.forward(identity) with \
       return value=>value forward(g) =>resume(g) end return f(7) end",
      "7" );
    ( "effect Ask[A] do ask:Nat -> A end fun main() => (r:Array[Nat,3]) do return handle \
       service:Ask[Array[Nat,3]] in perform service.ask(3) with return x=>x ask(n) \
       =>resume(iota(n)) end end",
      "[0,1,2]" );
    ( "effect Stop[E] do stop:E -> ! end fun abort[e:Stop[Nat]](x:Nat) => (r:!) effects {e} \
       ensures false on e.stop(error) ensures error==x do perform e.stop(x) end fun main() => \
       (r:Nat) ensures r==19 do return handle e:Stop[Nat] in abort[e](19) with return value=>0 \
       stop(error)=>error end end",
      "19" );
    ( "effect Stop[E] do stop:E -> ! end fun abort[e:Stop[Nat]](b:borrow Buffer[Nat],x:Nat) \
       effects {e} requires bufferLength(b)<bufferCapacity(b) ensures false on e.stop(error) \
       ensures error==x and bufferValues(b)==concat(old(bufferValues(b)),[x]) do assert \
       tryAppend(b,[x]) perform e.stop(x) end fun main() => (r:Bytes) do buffer b:Nat capacity 1 \
       do return handle e:Stop[Nat] in abort[e](b,19) with return value=>[] \
       stop(error)=>bufferValues(b) end end end",
      "[19]" );
    ( "effect Stop[E] do stop:E -> ! end effect Ask[A] do ask:Nat -> A end fun main() => (r:Nat) \
       do return handle e:Stop[Nat] in handle s:Ask[Nat] in perform s.ask(19)+100 with return x=>x \
       ask(input) =>resume(perform e.stop(input)) end with return x=>0 stop(error)=>error end end",
      "19" );
    ( "effect Ask[A] do ask:A -> A end fun get[e:Ask[Nat]](x:Nat) => (r:Nat) effects {e} do return \
       perform e.ask(x) end fun main() => (r:Nat) do var value:Nat=7 return handle \
       service:Ask[Nat] in (get[service](1)+get[service](3)) with return x=>x ask(input) \
       =>resume(value+input) end end",
      "18" );
    ( "effect Ask[A] do ask:Nat -> A end fun main() => (r:Nat) do buffer b:Nat capacity 1 do \
       assert tryAppend(b,[19]) return handle service:Ask[Nat] in perform service.ask(0) with \
       return x=>x ask(index) =>resume(bufferValues(b)[index]) end end end",
      "19" );
    ( "effect Ask[A] do ask:A -> A end fun main() => (r:Nat) ensures r==26 do return handle \
       service:Ask[Nat] in perform service.ask(19) with return x=>x ask(input) =>resume(input+7) \
       end end",
      "26" );
    ( "effect Ask[A] do ask:A -> Nat end fun main() => (r:Nat) do return handle \
       service:Ask[String] in perform service.ask(\"hello\") with return x=>x ask(input) \
       =>resume(19) end end",
      "19" );
    ( "effect Stop[E] do stop:E -> ! end fun main() => (r:Nat) ensures r==20 do return handle \
       errors:Stop[Nat] in perform errors.stop(19) with return x=>0 stop(error)=>error+1 end end",
      "20" );
    ( "effect Quit[A] do quit:() -> ! end fun main() => (r:Nat) do return handle errors:Quit[Nat] \
       in perform errors.quit() with return x=>0 quit()=>19 end end",
      "19" );
    ( "effect Query[A] do query:() -> A end fun main() => (r:Nat) do return handle \
       service:Query[Nat] in perform service.query() with return x=>x query() =>resume(19) end end",
      "19" );
    ( "effect Query[A] do query:() -> A end fun main() => (r:Nat) do return handle \
       service:Query[Nat] in perform service.query() with return x=>x query(input) =>resume(if \
       input==() then 19 else 7 end) end end",
      "19" );
    ( "effect Both[A] do both:(A,A) -> A end fun main() => (r:Nat) do return handle \
       service:Both[Nat] in perform service.both((19,7)) with return x=>x both(pair) \
       =>resume(pair.0-pair.1) end end",
      "12" );
    ( "effect Ask[A] do ask:A -> A end fun main() => (r:Nat) do return handle outer:Ask[Nat] in \
       handle inner:Ask[Nat] in perform inner.ask(7) with return x=>x ask(input) =>resume(perform \
       outer.ask(input+2)) end with return x=>x ask(input) =>resume(input*3) end end",
      "27" );
  ]

let bad =
  [
    "effect Nat[A] do ask:A -> A end";
    "effect Ask[A] do ask:A -> A end fun read[e:Ask[Nat]](b:borrow Buffer[Nat]) => (r:Nat) effects \
     {e} do return perform e.ask(0) end fun main() => (r:Nat) do buffer b:Nat capacity 1 do return \
     handle s:Ask[Nat] in read[s](b) with return x=>x ask(v) =>resume(bufferLength(b)) end end end";
    "effect Ask[A] do ask:() -> Nat end fun get[B,e:Ask[B]](x:B) => (r:Nat) effects {e} do return \
     perform e.ask() end fun main() => (r:Nat) do return handle s:Ask[Nat] in get[s](true) with \
     return x=>x ask() =>resume(19) end end";
    "effect Bad[A] do op:A -> A resume once end";
    "effect Bad[A] do op:A -> A resume never end";
    "effect Bad[A] do op:A -> ! resume tail_once end";
    "effect Bad[A] do op:Missing -> A end";
    "effect Bad[Nat] do op:() -> Nat end";
    "effect Ask[A] do ask:A -> A end effect Ask[B] do ask:B -> B end";
    "effect Ask[A] do ask:A -> A end fun main() => (r:Nat) do return handle s:Ask[Nat] in perform \
     s.ask(1) with return x=>x ask(v) =>resume wrong(v) end end";
    "effect Ask[A] do ask:A -> A end fun main() => (r:Nat) do return handle s:Ask[Nat] in perform \
     s.ask(1) with return x=>x ask() =>resume(1) end end";
    "effect Ask[A] do ask:A -> A end fun main() => (r:Nat) do return handle s:Ask[Nat] in perform \
     s.ask(1) with return x=>x other(v) =>resume(v) end end";
    "effect Ask[A] do ask:A -> A end fun main() => (r:Nat) do return handle s:Ask[Nat] in perform \
     s.ask(true) with return x=>x ask(v) =>resume(v) end end";
    "effect Ask[A] do ask:A -> A end fun main() => (r:Nat) do return handle s:Ask[Nat] in perform \
     s.ask(1) with return x=>x ask(v) =>resume(true) end end";
    "effect Ask[A] do ask:A -> A end fun get[e:Ask[Nat]]() => (r:Nat) effects {} do return perform \
     e.ask(1) end";
    "effect Ask[A] do ask:A -> A end fun main() => (r:Nat) do return handle s:Ask[Nat] in perform \
     s.ask(1) with return x=>x ask(v) =>resume(perform s.ask(v)) end end";
    "effect Stop[E] do stop:E -> ! end fun main() => (r:Nat) do return handle e:Stop[Nat] in \
     perform e.stop(1) with return x=>0 stop(v) =>resume(v) end end";
  ]

let () =
  List.iteri
    (fun index source ->
      ensure
        (rejects (fun () -> checked source))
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
      ( "effect Ask[A] do ask:Nat -> A end fun main() => (r:Array[Nat,2]) do let bad:Bytes=[7] \
         return handle s:Ask[Array[Nat,2]] in perform s.ask(0) with return x=>x ask(v) \
         =>resume(bad) end end",
        "ShapeMismatch" );
      ( "effect Ask[A] do ask:A -> Nat end fun main() => (r:Nat) do let bad:Bytes=[7] return \
         handle s:Ask[Array[Nat,2]] in perform s.ask(bad) with return x=>x ask(v) =>resume(19) end \
         end",
        "ShapeMismatch" );
      ( "effect Ask[A] do ask:Nat -> A end fun main() => (r:Nat) do let values:Array[Nat,0]=[] \
         return handle s:Ask[Nat] in perform s.ask(values[0]) with return x=>x ask(v) =>resume(19) \
         end end",
        "BoundsError" );
    ];
  let model =
    checked
      "effect Ask[A] do ask:A -> A end fun route(x:I64,y:I64) => (r:I64) do return handle \
       s:Ask[I64] in perform s.ask(x)-perform s.ask(y) with return value=>value ask(input) \
       =>resume(input*3+2) end end fun nested(x:I64,y:I64) => (r:I64) do return handle \
       outer:Ask[I64] in handle inner:Ask[I64] in perform inner.ask(x) with return value=>value \
       ask(input) =>resume(perform outer.ask(input+y)) end with return value=>value ask(input) \
       =>resume(input*3+2) end end"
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
            "module Service export effect Ask[A] do ask:A -> A end signature fun \
             query[e:Ask[Nat]](value:Nat) => (r:Nat) effects {e} end fun \
             query[service:Ask[Nat]](input:Nat) => (result:Nat) effects {service} do return \
             perform service.ask(input) end";
          write application
            "import \"service.l\" as S fun main() => (r:Nat) do return handle service:S::Ask[Nat] \
             in S::query[service](19) with return x=>x ask(value) =>resume(value+7) end end";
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
                (rejects (fun () -> L_language.Modules.load ~file:application |> Elaborate.check))
                "private or mismatched custom effect interface accepted")
            [
              "module Service effect Ask[A] do ask:A -> A end signature fun \
               query[e:Ask[Nat]](x:Nat) => (r:Nat) effects {e} end fun query[e:Ask[Nat]](x:Nat) => \
               (r:Nat) effects {e} do return perform e.ask(x) end";
              "module Service export effect Ask[A] do ask:A -> A end effect Other[A] do ask:A -> A \
               end signature fun query[e:Ask[Nat]](x:Nat) => (r:Nat) effects {e} end fun \
               query[e:Other[Nat]](x:Nat) => (r:Nat) effects {e} do return perform e.ask(x) end";
              "module Service record Secret do value:Nat end export effect Ask[A] do ask:Secret -> \
               A end signature fun query[e:Ask[Nat]](x:Nat) => (r:Nat) effects {e} end fun \
               query[e:Ask[Nat]](x:Nat) => (r:Nat) effects {e} do return x end";
            ]));
  Printf.printf "%d custom effect, request, protocol, and native checks passed\n" !checks
