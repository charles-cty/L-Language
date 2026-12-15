open L_language
open Harness

let cases =
  [
    ( "nearest lexical continuation",
      "fun main() => (r:Nat) do return handle outer:Reader[Nat] in perform outer.get()+1 with \
       return x=>x get()=>do let nested:Nat=handle inner:Reader[Bool] in perform inner.get() with \
       return b=>if b then 8 else 10 end get()=>resume(true)+2 end return resume(nested)+3 end end \
       end",
      "14" );
    ( "outer continuation after abortive clause",
      "fun main() => (r:Nat) do return handle outer:Reader[Nat] in perform outer.get()+1 with \
       return x=>x get()=>do let nested:Nat=handle stop:Fail[Nat] in perform stop.fail(3) with \
       return x=>0 fail(n)=>n+4 end return resume(nested)+2 end end end",
      "10" );
    ( "handler inside callback",
      "fun main() => (r:Nat) do let f=fun()=>handle e:Reader[Nat] in perform e.get()+2 with return \
       x=>x*3 get()=>resume(5)+1 end return f() end",
      "22" );
    ( "mutable capture across resume",
      "fun main() => (r:Nat) do var x:Nat=0 let result=handle e:Reader[Nat] in do let \
       ignored=perform e.get() x:=10 return x end with return n=>n get()=>do x:=3 let before=x let \
       answer=resume(7) return before+answer+x end end return result+x end",
      "33" );
    ( "array capture assignment",
      "fun main() => (r:Bytes) do var xs:Bytes=[0,0] let ignored=handle e:Reader[Nat] in perform \
       e.get() with return n=>n get()=>do xs:=[3,7] return resume(0) end end return xs end",
      "[3,7]" );
    ( "exclusive early return",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+1 with return x=>x ask()=>do if true then return resume(7) else let ignored=0 end \
       return resume(3) end end end",
      "8" );
    ( "resume in exiting loop",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+1 with return x=>x ask()=>do while true do return resume(7) end return 0 end end \
       end",
      "8" );
    ( "tail request transformed answer",
      "fun get[e:Reader[Array[Nat,2]]]() => (r:Array[Nat,2]) effects {e} do return perform e.get() \
       end fun main() => (r:Bytes) do return handle e:Reader[Array[Nat,2]] in get[e]() with return \
       x=>concat(x,[9]) get()=>resume([3,7]) end end",
      "[3,7,9]" );
    ( "borrowed tail forwarding",
      "fun set(xs:borrow MutSlice[Nat]) => (r:Nat) do fill(xs,9) return 1 end fun \
       forward(xs:borrow MutSlice[Nat]) => (r:Nat) do return set(xs) end fun main() => (r:Bytes) \
       do var xs:Bytes=[1,2] borrow splitMut(xs,1) as (a,b) do let ignored=forward(a) end return \
       xs end",
      "[9,2]" );
    ( "non-tail",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+2 with return x=>x*3 ask()=>resume(5)+1 end end",
      "22" );
    ( "answer type",
      "effect Ask do ask:() -> Nat end fun main() => (r:String) do return handle e:Ask in perform \
       e.ask()+2 with return x=>\"done\" ask()=>if resume(5)==\"done\" then \"yes\" else \"no\" \
       end end end",
      "\"yes\"" );
    ( "discard",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+100 with return x=>x*3 ask()=>7 end end",
      "7" );
    ( "twice requested",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+perform e.ask() with return x=>x*3 ask()=>resume(5)+1 end end",
      "32" );
    ( "cross-call",
      "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {e} do return perform \
       e.ask()+2 end fun main() => (r:Nat) do return handle e:Ask in get[e]() with return x=>x*3 \
       ask()=>resume(5)+1 end end",
      "22" );
    ( "nested",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle outer:Ask in handle \
       inner:Ask in perform inner.ask()+perform outer.ask() with return x=>x*2 ask()=>resume(3)+4 \
       end with return x=>x*5 ask()=>resume(7)+6 end end",
      "126" );
    ( "branch",
      "effect Ask do ask:Nat -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask(0)+perform e.ask(1) with return x=>x ask(n)=>if n==0 then resume(3)+10 else \
       resume(7)+20 end end end",
      "40" );
    ( "abort from clause",
      "effect Stop do stop:Nat -> ! end effect Ask do ask:() -> Nat end fun main() => (r:Nat) do \
       return handle stop:Stop in handle e:Ask in perform e.ask()+100 with return x=>x \
       ask()=>perform stop.stop(7) end with return x=>x stop(n)=>n+1 end end",
      "8" );
    ( "discard cross-call resource",
      "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {e} do buffer b:Nat \
       capacity 3 do return perform e.ask()+100 end end fun main() => (r:Nat) do return handle \
       e:Ask in get[e]() with return x=>x ask()=>7 end end",
      "7" );
    ( "block around resume",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+2 with return x=>x*3 ask()=>do let before:Nat=4 let after=resume(5) return \
       before+after end end end",
      "25" );
    ( "resources across resume",
      "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {e} do buffer b:Nat \
       capacity 1 do return perform e.ask()+2 end end fun main() => (r:Nat) do return handle e:Ask \
       in get[e]() with return x=>x*3 ask()=>do buffer b:Nat capacity 1 do assert tryAppend(b,[9]) \
       let result=resume(5) return result+bufferValues(b)[0] end end end end",
      "30" );
    ( "abort through resumed resource",
      "effect Ask do ask:() -> Nat end effect Stop do stop:Nat -> ! end fun main() => (r:Nat) do \
       return handle stop:Stop in handle e:Ask in do let n=perform e.ask() return perform \
       stop.stop(n) end with return x=>0 ask()=>do buffer b:Nat capacity 1 do let result=resume(5) \
       return result+1 end end end with return x=>x stop(n)=>n+1 end end",
      "6" );
  ]

let bad =
  [
    "effect Ask do ask:() -> Nat resume tail_once end";
    "effect Ask do ask:() -> Nat resume once end";
    "effect Stop do stop:() -> ! resume never end";
    "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
     e.ask() with return x=>x ask()=>resume(1)+resume(2) end end";
    "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
     e.ask() with return x=>x ask()=>do let saved=resume return 7 end end end";
    "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
     e.ask() with return x=>x ask()=>resume(true) end end";
    "effect Stop do stop:() -> ! end fun main() => (r:Nat) do return handle e:Stop in perform \
     e.stop() with return x=>0 stop()=>resume(1) end end";
    "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
     e.ask() with return x=>x ask()=>do let f=fun()=>resume(1) return f() end end end";
  ]

let scope_rejections =
  [
    ( "removed continuation binder",
      "fun main() => (r:Nat) do return handle e:Reader[Nat] in perform e.get() with return x=>x \
       get() resume k=>resume(1) end end",
      "handler continuation binders have been removed; use resume(value) in the clause" );
    ( "removed named resume",
      "fun main() => (r:Nat) do return handle e:Reader[Nat] in perform e.get() with return x=>x \
       get()=>resume k(1) end end",
      "named resumptions have been removed; use resume(value)" );
    ( "resume outside operation clause",
      "fun main() => (r:Nat) do return resume(1) end",
      "resume requires an enclosing operation clause that does not return !" );
    ( "abortive clause masks outer continuation",
      "fun main() => (r:Nat) do return handle outer:Reader[Nat] in perform outer.get()+1 with \
       return x=>x get()=>handle stop:Fail[Nat] in perform stop.fail(3) with return x=>0 \
       fail(n)=>resume(n) end end end",
      "resume requires an enclosing operation clause that does not return !" );
  ]

let () =
  List.iter
    (fun (label, source, wanted) ->
      let message =
        try
          ignore (parse_and_check source);
          None
        with Diagnostic.Error (_, message) -> Some message
      in
      ensure (message = Some wanted) label)
    scope_rejections;
  List.iter
    (fun source -> ensure (rejects (fun () -> parse_and_check source)) "affine rejection")
    bad;
  List.iter
    (fun (name, source, expected) ->
      let checked =
        try parse_and_check ~file:(name ^ ".l") source
        with Diagnostic.Error (_, message) -> failwith (name ^ ": " ^ message)
      in
      let admitted = Prove.admit checked in
      expect ~label:(name ^ " interpreter") (fun () -> interpreted admitted) (Ok expected);
      expect ~label:(name ^ " native") (fun () -> native admitted) (Ok expected))
    cases;
  let contract expected =
    parse_and_check
      ("effect Ask do ask:() -> Nat end fun main() => (r:Nat) ensures r==" ^ string_of_int expected
     ^ " do return handle e:Ask in perform e.ask()+2 with return x=>x*3 ask()=>resume(5)+1 end end"
      )
  in
  ensure (Prove.success (Prove.run (contract 22))) "non-tail handler postcondition";
  ensure (not (Prove.success (Prove.run (contract 21)))) "false non-tail handler postcondition";
  Printf.printf "%d affine effect checks passed\n" !checks
