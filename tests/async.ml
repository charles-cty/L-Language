open L_language
open Harness

let both expected p =
  let p = proved p in
  expected_interpreted ~expected:(Ok expected) p;
  expected_native ~expected:(Ok expected) p

let scheduled body =
  Modules.load_source ~file:"../examples/async.l" ("import \"../stdlib/async.l\" as Async\n" ^ body)
  |> Elaborate.check

let parked tail =
  "effect Ask do ask:() -> Nat end fun main() => (r:Nat) do store ready:affine fn(Nat)->Nat do let \
   first=handle a:Ask in perform a.ask()+1 with return x=>x ask(k)=>do storePush(ready,k) return 0 \
   end end " ^ tail ^ " end end"

let () =
  both "[Async::Ready(42),Async::Ready(41),Async::Ready(7)]"
    (Modules.load ~file:"../examples/async.l" |> Elaborate.check);
  both "[Async::Pending,Async::Pending,Async::Ready(9)]"
    (scheduled
       {|fun main() => (r:Array[Async::Future[Nat],3]) do
      return Async::runAll([
        fun(a)=>do let x=Async::await[a](1) return 1 end,
        fun(a)=>do let x=Async::await[a](0) return 2 end,
        fun(a)=>match Async::await[a](8) with Async::Pending=>9 Async::Ready(v)=>v end])
    end|});
  both "[Async::Ready(42),Async::Ready(17)]"
    (scheduled
       {|fun through[A,r:Effect](f:fn()->A effects {|r}) => (out:A) effects {|r} do return f() end
fun main() => (r:Array[Async::Future[Nat],2]) do
  return handle ambient:Reader[Nat] in Async::runAll([
    fun(a:Async::Async[Nat])=>do
      let x=through(fun()=>Async::await[a](1))
      return match x with Async::Ready(n)=>n+perform ambient.get() Async::Pending=>0 end
    end,
    fun(a)=>do through(fun()=>Async::yield[a]()) return 17 end
  ]) with return x=>x get(again)=>again(25) end
end
|});
  both "42"
    (parse_and_check
       {|effect Test do step: () -> Nat end
fun main() => (r:Nat) do
    store q:affine fn(Nat)->Nat do
        let first=handle a:Test in perform a.step()+perform a.step() with
          return done=>done
          step(here)=>do storePush(q,here) return 0 end
        end
        let t=storeTake(q,0)
        let again=t(19)
        let j=storeTake(q,0)
        return j(23)
    end
end
|});
  both "23"
    (parse_and_check
       {|effect Select do step:Nat -> Nat end
fun move(x:Nat) => (r:Nat) do return x+1 end
fun suspend() => (r:Nat) do return 18 end
fun main() => (r:Nat) do
    store q:affine fn(Nat)->Nat do
        let first=handle a:Select in perform a.step(1)+perform a.step(0)+perform a.step(2) with
          return done=>done
          step(n,k)=>if n==0 then do storePush(q,k) return 0 end else k(move(n)) end
        end
        let t=storeTake(q,0)
        return t(suspend())
    end
end
|});
  both "[Async::Ready([7,8,9]),Async::Ready([7,8,9])]"
    (scheduled
       {|fun main() => (r:Array[Async::Future[Bytes],2]) do
    let start:Bytes=[7,8,9]
    return Async::runAll([
        fun(a)=>do
            let item=Async::await[a](1)
            Async::yield[a]()
            return match item with Async::Ready(x)=>x Async::Pending=>[] end
        end,
        fun(a)=>do
            Async::yield[a]()
            return start
        end
    ])
end
|});
  both "[Async::Ready(23)]"
    (scheduled
       {|fun main() => (r:Array[Async::Future[Nat],1]) do
      return handle reader:Reader[Nat] in Async::runAll([
        fun(a)=>do Async::yield[a]() return perform reader.get() end])
      with return x=>x get(k)=>k(23) end
    end|});
  List.iter
    (fun (expected, tail) -> both expected (parse_and_check (parked tail)))
    [
      ("42", "let k=storeTake(ready,0) return first+k(41)");
      ("3", "let k=storeTake(ready,0) let other=k return other(2)");
      ("1", "return storeSize(ready)");
      ("0", "let k=storeTake(ready,0) return storeSize(ready)");
      ("0", "let k=storeTake(ready,0) drop(k) return storeSize(ready)");
      ("9", "let k=storeTake(ready,0) storePush(ready,k) let j=storeTake(ready,0) return j(8)");
    ];
  both "([3,4],[1,2])"
    (parse_and_check
       {|fun main() => (r:(Bytes,Bytes)) do
    store q:Bytes do
      region work do storePush(q,[1,2]) storePush(q,[3,4]) end
      return (storeTake(q,1),storeTake(q,0))
    end end|});
  both "[7,8]"
    (parse_and_check
       {|fun put[T](outer:borrow mut Store[Store[T]],child:Store[T]) do
  storePush(outer,child)
end
fun main() => (r:Bytes) do
  store table:Store[Bytes] do
    store q:Bytes do
      storePush(q,[7,8])
      let part=q
      put(table,part)
    end
    let child=storeTake(table,0)
    return storeTake(child,0)
  end
end
|});
  both "0" (parse_and_check "fun main() => (r:Nat) do store q:Nat do return 0 end end");
  both "42" (parse_and_check "fun main() => (r:Nat) do store q:Nat do let next=q return 42 end end");
  both "8"
    (parse_and_check
       {|fun main() => (r:Nat) do
    return handle stop:Fail[Nat] in do
      store q:affine fn(Nat)->Nat effects {stop,div,trap} do
        let first:Nat=handle reader:Reader[Nat] in do
          buffer b:Nat capacity 1 do
            let x=perform reader.get()
            return perform stop.fail(x)
          end
        end with return x=>0 get(k)=>do storePush(q,k) return 0 end end
        let token=storeTake(q,0)
        buffer other:Nat capacity 2 do return token(8) end
      end
    end with return x=>x fail(code)=>code end
  end|});
  both "[8,9]"
    (parse_and_check
       {|fun main() => (r:Bytes) do
    store q:affine fn(Nat)->Bytes do
      let first:Bytes=handle a:Reader[Nat] in do
        buffer b:Nat capacity 2 do
          assert tryAppend(b,[1,9])
          borrow bufferView(b) as view do
            let n=perform a.get()
            viewWrite(view,0,n)
            return values(view)
          end
        end
      end with return x=>x get(k)=>do storePush(q,k) return [] end end
      let token=storeTake(q,0)
      return token(8)
    end
  end|});
  let bounds =
    parse_and_check "fun main() => (r:Nat) do store q:Nat do return storeTake(q,0) end end"
    |> proved
  in
  expected_interpreted ~expected:(Error "BoundsError") bounds;
  expected_native ~expected:(Error "BoundsError") bounds;
  let unproved =
    parse_and_check
      {|fun main() => (r:Nat) do
    store q:affine fn(Nat)->Nat do
      let first=handle e:Reader[Nat] in do
        let n=perform e.get()
        have false by auto
        return n
      end with return x=>x get(k)=>do storePush(q,k) return 0 end end
      let k=storeTake(q,0)
      return k(1)
    end end|}
  in
  ensure (not (Prove.success (Prove.run unproved))) "unchecked deferred suffix";
  let invalid code = ensure (rejects (fun () -> parse_and_check code)) ("accepted " ^ code) in
  List.iter
    (fun s -> invalid (parked ("let k=storeTake(ready,0) " ^ s)))
    [
      "return k(0)+k(1)";
      "storePush(ready,k) return k(1)";
      "let j=k return k(0)";
      "drop(k) return k(1)";
      "var a:Bytes=[1,2] borrow splitMut(a,1) as (x,y) do return k(1) end";
      "return k(true)";
      "store other:affine fn(Nat)->Nat do storePush(other,k) end return 0";
      "let f=fun()=>k(2) return f()+f()";
    ];
  List.iter
    (fun arm ->
      invalid
        ("fun main() => (r:Nat) do return handle e:Reader[Nat] in perform e.get() with return x=>x "
       ^ arm ^ " end end"))
    [
      "get()=>resume(1)";
      "get(k)=>resume(1)";
      "get(k)=>resume(k,1)";
      "get()=>1";
      "get(k)=>suspend()";
      "get(k)=>handle stop:Fail[Nat] in perform stop.fail(3) with return x=>0 fail(n)=>k(n) end";
    ];
  ensure
    (rejects (fun () ->
         parse_and_check
           {|effect Choice do pick:Nat -> Nat end
      fun main() => (r:Nat) do
        store q:affine fn(Nat)->Nat do
          return handle a:Choice in perform a.pick(0)+perform a.pick(1) with
            return x=>x
            pick(n,k)=>if n==0 then k(n)+1 else do storePush(q,k) return 0 end end
          end
        end end|}
         |> Prove.admit))
    "non-tail resumer retained by transferable handler";
  invalid
    {|fun main() => (r:Nat) do
    store ready:affine fn(Nat)->Nat do
      return handle outer:Reader[Nat] in
        handle e:Reader[Nat] in perform e.get()+perform outer.get() with
        return x=>x get(k)=>do storePush(ready,k) return 0 end end
      with return x=>x get(k)=>k(1) end
    end end|};
  invalid
    {|fun main() => (r:Nat) do
    buffer b:Nat capacity 1 do
      store q:affine fn(Nat)->Nat do
        return handle a:Reader[Nat] in perform a.get()+bufferLength(b) with
          return x=>x get(k)=>do storePush(q,k) return 0 end end
      end
    end end|};
  invalid
    {|fun main() => (r:Nat) do
    var x:Nat=1
    store q:affine fn(Nat)->Nat do
      return handle a:Reader[Nat] in perform a.get()+x with
        return n=>n get(k)=>do storePush(q,k) return 0 end end
    end end|};
  invalid
    {|fun main() => (r:Nat) do
      return handle a:Reader[Nat] in perform a.get() with
        return n=>n get(k)=>do store q:affine fn(Nat)->Nat do storePush(q,k) end return 0 end end
    end|};
  invalid
    {|fun main() => (r:Nat) do
    store q:affine fn(Nat)->Nat do
      return handle a:Reader[Nat] in perform a.get() with
        return n=>n get(k)=>do storePush(q,k) return k(0) end end
    end end|};
  List.iter invalid
    [
      "fun bad(s:borrow mut Store[Nat]) do let other=s end";
      "fun use(s:Store[Nat]) do end fun bad(s:borrow mut Store[Nat]) do use(s) end";
      "fun bad(s:Store[Nat]) do let other=s storePush(s,0) end";
      "fun bad(s:Store[Nat]) do while true do let other=s end end";
      "fun bad(s:Store[Nat]) do storePush(s,do let other=s return 1 end) end";
      "fun bad(s:Store[Nat]) do store parent:Store[Nat] do storePush(parent,s) storePush(parent,s) \
       end end";
      "fun bad(s:borrow mut Store[Nat],t:borrow mut Store[Nat]) do end fun main() do store q:Nat do \
       bad(q,q) end end";
    ];
  both "42"
    (Modules.load_source ~file:"../examples/async.l"
       {|import "../stdlib/queue.l" as Queue
fun main() => (r:Nat) do
    store ready:affine fn()->Nat do
        let first=handle a:Reader[Nat] in perform a.get()+1 with
            return x=>x
            get(k)=>do
                let task=fun()=>k(41)
                Queue::push(ready,task)
                return 0
            end
        end
        let task=Queue::pop(ready)
        return first+task()
    end
end
|}
    |> Elaborate.check);
  invalid
    {|effect Choice do pick:Nat -> Nat end
fun main() => (r:Nat) do
 store q:affine fn(Nat)->Nat do
   let n=handle a:Choice in perform a.pick(0)+perform a.pick(1) with
     return x=>x
     pick(n,k)=>if n==0 then do let h=k return h(5)+1 end else do storePush(q,k) return 0 end end
   end
   let f=storeTake(q,0)
   return n+f(3)
 end end
|};
  both "42"
    (parse_and_check
       {|fun main() => (r:Nat) do
    store q:affine fn(())->Nat do
        let x:Nat=handle e:Reader[()] in do let _u=perform e.get() return 42 end with
          return n=>n get(k)=>do storePush(q,k) return 0 end end
        let task=storeTake(q,0)
        return task(())
    end
end
|});
  let stress =
    scheduled
      {|fun main() => (r:Array[Async::Future[Nat],1]) do
    return Async::runAll([fun(a)=>do
      var i:Nat=0
      while i<500000 do Async::yield[a]() i:=i+1 end
      return i
    end])
  end|}
    |> proved
  in
  let expected = Ok "[Async::Ready(500000)]" in
  let limits = { Interpret.steps = 100_000_000; elements = 50_000_000 } in
  expected_interpreted ~limits ~expected stress;
  expected_native ~limits ~sanitize:false ~stack:2_097_152 ~address_space:67_108_864 ~expected
    stress;
  Printf.printf "%d deferred resumption, region, and scheduler checks passed\n" !checks
