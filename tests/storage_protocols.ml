open L_language
open Harness

let cases =
  [
    ( {|fun main() => (r:Bytes) do
 buffer b:Nat capacity 4 do
  let borrow push=fun(x:Nat)=>tryAppend(b,[x])
  assert push(1)
  assert push(2)
  borrow splitMutChecked(b,1) as (a,c) do
    let borrow p=(a,c)
    fill(p.0,7)
    let borrow inc=fun()=>viewWrite(c,0,c[0]+1)
    inc()
  end
  return bufferValues(b)
 end
end
|},
      "[7,3]" );
    ( {|effect Edit do edit:borrow mut Buffer[Nat] -> Nat end
fun send[e:Edit](b:borrow mut Buffer[Nat]) => (r:Nat) effects {e} do return perform e.edit(b) end
fun main() => (r:Bytes) do
 buffer b:Nat capacity 1 do
   let n=handle e:Edit in send[e](b) with return x=>x
     edit(x, k)=>k(do bufferReserve(x,3) let ok=tryAppend(x,[1,2,3]) return bufferLength(x) end)
   end
   return bufferValues(b)
 end
end
|},
      "[1,2,3]" );
    ( {|effect Edit do edit:borrow mut MutSlice[Nat] -> () end
fun main() => (r:Bytes) do
 buffer b:Nat capacity 2 do
   assert tryAppend(b,[1,2])
   borrow bufferView(b) as v do
     handle e:Edit in perform e.edit(v) with return x=>x
       edit(x, k)=>k(fill(x,7))
     end
   end
   return bufferValues(b)
 end
end
|},
      "[7,7]" );
    ( {|fun edit[A](v:borrow mut MutSlice[A],x:A) do fill(v,x) end
fun put[A](b:borrow mut Buffer[A],x:A) => (r:Bool) do return tryAppend(b,[x]) end
fun main() => (r:Bytes) do buffer b:Nat capacity 1 do
  let ok=put(b,2)
  borrow bufferView(b) as v do edit(v,7) end
  return bufferValues(b)
end end
|},
      "[7]" );
    ( {|fun main() => (r:Bytes) do buffer b:Nat capacity 1 do
  let borrow push=fun()=>tryAppend(b,[7])
  buffer b:Nat capacity 1 do assert push() end
  return bufferValues(b)
 end end|},
      "[7]" );
    ( {|fun main() => (r:Bytes) do buffer a:Nat capacity 1 do buffer b:Nat capacity 1 do
  let borrow p=(a,b)
  let ok=tryAppend(p.0,[7]) let ok=tryAppend(p.1,[9])
  return concat(bufferValues(a),bufferValues(b))
 end end end|},
      "[7,9]" );
    ( {|fun edit[A](b:borrow mut Buffer[A],f:fn(borrow mut Buffer[A])->()) do f(b) end
 fun main() => (r:Bytes) do buffer b:Nat capacity 1 do assert tryAppend(b,[7])
 edit(b,fun(x:borrow mut Buffer[Nat])=>bufferTruncate(x,0))
 return bufferValues(b) end end|},
      "[]" );
    ( {|effect Edit do put:borrow mut Buffer[Nat] -> () end
 fun main() => (r:Bytes) do buffer b:Nat capacity 1 do
 assert tryAppend(b,[1])
 handle e:Edit in perform e.put(b) with return x=>x put(x, k)=>k(bufferTruncate(x,0)) end
 assert bufferLength(b)==0
 return bufferValues(b) end end|},
      "[]" );
  ]

let unsafe =
  [
    {|fun bad(b:borrow mut Buffer[Nat]) do let borrow p=(b,b) end|};
    {|fun bad(b:borrow mut Buffer[Nat]) => (r:fn()->Nat) do let borrow f=fun()=>bufferLength(b) return f end|};
    {|fun bad(b:borrow mut Buffer[Nat]) do let borrow f=fun()=>bufferLength(b)
   borrow bufferView(b) as v do let n=f() end end|};
    {|fun bad(b:borrow mut Buffer[Nat]) do let borrow f=fun(x:borrow mut Buffer[Nat])=>bufferLength(b) let n=f(b) end|};
    {|fun bad(b:borrow mut Buffer[Nat]) do let borrow f=fun()=>bufferLength(b) let alias=f end|};
    {|fun bad(a:borrow mut Buffer[Nat],b:borrow mut Buffer[Nat]) do let borrow p=(a,b)
    borrow bufferView(a) as v do let n=bufferLength(p.0) end end|};
    {|fun bad(a:borrow mut Buffer[Nat],b:borrow mut Buffer[Nat]) do let borrow p=(a,b)
    let q=p end|};
    {|fun bad[A](a:borrow mut Buffer[A]) => (r:A) do return a end|};
    {|fun bad[A](a:borrow mut Buffer[A]) do let x=tryAppend(a,[1]) end|};
    {|effect Bad do send:borrow mut Buffer[Nat] -> ! end fun main() do end|};
    {|effect Bad do send:() -> borrow mut Buffer[Nat] end fun main() do end|};
    {|effect Bad do send:borrow mut Buffer[Nat] -> () end
   fun bad(a:borrow mut Buffer[Nat]) do handle e:Bad in perform e.send(a) with return x=>x
      send(b, k)=>do k(()) bufferTruncate(b,0) end end end|};
    {|effect Bad do send:borrow mut Buffer[Nat] -> () end
   fun bad(a:borrow mut Buffer[Nat]) do handle e:Bad in perform e.send(a) with return x=>x
      send(b, k)=>k(bufferTruncate(a,0)) end end|};
    {|effect Bad do send:borrow mut Buffer[Nat] -> Nat end
   fun bad(a:borrow mut Buffer[Nat]) => (r:Nat) do
     return handle r:Reader[Nat] in handle e:Bad in perform e.send(a) with return x=>x
       send(b, k)=>k(perform r.get()) end with return x=>x get(k)=>k(bufferLength(a)) end end|};
  ]

let () =
  List.iteri
    (fun i (source, want) ->
      try
        let p = parse_and_check source |> Prove.admit in
        ensure (interpreted p = Ok want) ("interpreter " ^ string_of_int i);
        ensure (native p = Ok want) ("native " ^ string_of_int i)
      with Diagnostic.Error (at, msg) -> failwith (string_of_int i ^ Diagnostic.render (at, msg)))
    cases;
  List.iteri
    (fun i source ->
      ensure (rejects (fun () -> parse_and_check source)) ("unsafe transfer " ^ string_of_int i))
    unsafe;
  let stale =
    parse_and_check
      {|effect Edit do put:borrow mut Buffer[Nat] -> () end
   fun test(b:borrow mut Buffer[Nat]) requires bufferLength(b)==1 ensures bufferLength(b)==1 do
   handle e:Edit in perform e.put(b) with return x=>x put(x, k)=>k(bufferTruncate(x,0)) end end|}
  in
  ensure (not (Prove.success (Prove.run stale))) "resumption must return updated state";
  Printf.printf "%d storage, transfer and capture checks passed\n" !checks
