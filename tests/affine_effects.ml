open L_language
open Harness

let cases =
  [
    ( "nearest lexical continuation",
      "fun main() => (r:Nat) do return handle outer:Reader[Nat] in perform outer.get()+1 with \
       return x=>x get(k)=>do let nested:Nat=handle inner:Reader[Bool] in perform inner.get() with \
       return b=>if b then 8 else 10 end get(k)=>k(true)+2 end return k(nested)+3 end end end",
      "14" );
    ( "outer continuation after abortive clause",
      "fun main() => (r:Nat) do return handle outer:Reader[Nat] in perform outer.get()+1 with \
       return x=>x get(k)=>do let nested:Nat=handle stop:Fail[Nat] in perform stop.fail(3) with \
       return x=>0 fail(n)=>n+4 end return k(nested)+2 end end end",
      "10" );
    ( "handler inside callback",
      "fun main() => (r:Nat) do let f=fun()=>handle e:Reader[Nat] in perform e.get()+2 with return \
       x=>x*3 get(k)=>k(5)+1 end return f() end",
      "22" );
    ( "mutable capture across resume",
      "fun main() => (r:Nat) do var x:Nat=0 let result=handle e:Reader[Nat] in do let \
       ignored=perform e.get() x:=10 return x end with return n=>n get(k)=>do x:=3 let before=x \
       let answer=k(7) return before+answer+x end end return result+x end",
      "33" );
    ( "array capture assignment",
      "fun main() => (r:Bytes) do var xs:Bytes=[0,0] let ignored=handle e:Reader[Nat] in perform \
       e.get() with return n=>n get(k)=>do xs:=[3,7] return k(0) end end return xs end",
      "[3,7]" );
    ( "exclusive early return",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+1 with return x=>x ask(k)=>do if true then return k(7) else let ignored=0 end \
       return k(3) end end end",
      "8" );
    ( "resume in exiting loop",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+1 with return x=>x ask(k)=>do while true do return k(7) end return 0 end end end",
      "8" );
    ( "tail request transformed answer",
      "fun get[e:Reader[Array[Nat,2]]]() => (r:Array[Nat,2]) effects {e} do return perform e.get() \
       end fun main() => (r:Bytes) do return handle e:Reader[Array[Nat,2]] in get[e]() with return \
       x=>concat(x,[9]) get(k)=>k([3,7]) end end",
      "[3,7,9]" );
    ( "borrowed tail forwarding",
      "fun set(xs:borrow mut MutSlice[Nat]) => (r:Nat) do fill(xs,9) return 1 end fun \
       forward(xs:borrow mut MutSlice[Nat]) => (r:Nat) do return set(xs) end fun main() => (r:Bytes) \
       do var xs:Bytes=[1,2] borrow splitMut(xs,1) as (a,b) do let ignored=forward(a) end return \
       xs end",
      "[9,2]" );
    ( "non-tail",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+2 with return x=>x*3 ask(k)=>k(5)+1 end end",
      "22" );
    ( "answer type",
      "effect Ask do ask:() -> Nat end fun main() => (r:String) do return handle e:Ask in perform \
       e.ask()+2 with return x=>\"done\" ask(k)=>if k(5)==\"done\" then \"yes\" else \"no\" end \
       end end",
      "\"yes\"" );
    ( "discard",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+100 with return x=>x*3 ask(k)=>7 end end",
      "7" );
    ( "twice requested",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+perform e.ask() with return x=>x*3 ask(k)=>k(5)+1 end end",
      "32" );
    ( "cross-call",
      "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {e} do return perform \
       e.ask()+2 end fun main() => (r:Nat) do return handle e:Ask in get[e]() with return x=>x*3 \
       ask(k)=>k(5)+1 end end",
      "22" );
    ( "nested",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle outer:Ask in handle \
       inner:Ask in perform inner.ask()+perform outer.ask() with return x=>x*2 ask(k)=>k(3)+4 end \
       with return x=>x*5 ask(k)=>k(7)+6 end end",
      "126" );
    ( "branch",
      "effect Ask do ask:Nat -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask(0)+perform e.ask(1) with return x=>x ask(n, k)=>if n==0 then k(3)+10 else k(7)+20 end \
       end end",
      "40" );
    ( "abort from clause",
      "effect Stop do stop:Nat -> ! end effect Ask do ask:() -> Nat end fun main() => (r:Nat) do \
       return handle stop:Stop in handle e:Ask in perform e.ask()+100 with return x=>x \
       ask(k)=>perform stop.stop(7) end with return x=>x stop(n)=>n+1 end end",
      "8" );
    ( "discard cross-call resource",
      "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {e} do buffer b:Nat \
       capacity 3 do return perform e.ask()+100 end end fun main() => (r:Nat) do return handle \
       e:Ask in get[e]() with return x=>x ask(k)=>7 end end",
      "7" );
    ( "block around resume",
      "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
       e.ask()+2 with return x=>x*3 ask(k)=>do let before:Nat=4 let after=k(5) return before+after \
       end end end",
      "25" );
    ( "resources across resume",
      "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {e} do buffer b:Nat \
       capacity 1 do return perform e.ask()+2 end end fun main() => (r:Nat) do return handle e:Ask \
       in get[e]() with return x=>x*3 ask(k)=>do buffer b:Nat capacity 1 do assert \
       tryAppend(b,[9]) let result=k(5) return result+bufferValues(b)[0] end end end end",
      "30" );
    ( "abort through resumed resource",
      "effect Ask do ask:() -> Nat end effect Stop do stop:Nat -> ! end fun main() => (r:Nat) do \
       return handle stop:Stop in handle e:Ask in do let n=perform e.ask() return perform \
       stop.stop(n) end with return x=>0 ask(k)=>do buffer b:Nat capacity 1 do let result=k(5) \
       return result+1 end end end with return x=>x stop(n)=>n+1 end end",
      "6" );
  ]

let bad =
  [
    "effect Ask do ask:() -> Nat resume tail_once end";
    "effect Ask do ask:() -> Nat resume once end";
    "effect Stop do stop:() -> ! resume never end";
    "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
     e.ask() with return x=>x ask(k)=>k(1)+k(2) end end";
    "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
     e.ask() with return x=>x ask(k)=>do let saved=resume return 7 end end end";
    "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
     e.ask() with return x=>x ask(k)=>k(true) end end";
    "effect Stop do stop:() -> ! end fun main() => (r:Nat) do return handle e:Stop in perform \
     e.stop() with return x=>0 stop()=>k(1) end end";
    "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do return handle e:Ask in perform \
     e.ask() with return x=>x ask(k)=>do let f=fun()=>k(1) return f()+f() end end end";
  ]

let scope_rejections =
  [
    ( "implicit continuation",
      "fun main() => (r:Nat) do return handle e:Reader[Nat] in perform e.get() with return x=>x \
       get()=>7 end end",
      "expected a request and one continuation binder" );
    ( "resume outside operation clause",
      "fun main() => (r:Nat) do return resume(k,1) end",
      "unsupported primitive resume" );
    ( "abortive clause has no continuation",
      "fun main() => (r:Nat) do return handle stop:Fail[Nat] in perform stop.fail(3) with return \
       x=>0 fail(n,k)=>k(n) end end",
      "abortive operation has no continuation" );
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
     ^ " do return handle e:Ask in perform e.ask()+2 with return x=>x*3 ask(k)=>k(5)+1 end end")
  in
  ensure (Prove.success (Prove.run (contract 22))) "non-tail handler postcondition";
  ensure (not (Prove.success (Prove.run (contract 21)))) "false non-tail handler postcondition";
  Printf.printf "%d affine effect checks passed\n" !checks
