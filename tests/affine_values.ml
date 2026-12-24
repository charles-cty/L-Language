open Harness

let both expected src =
  let p = parse_and_check src |> proved in
  expected_interpreted ~expected:(Ok expected) p;
  expected_native ~expected:(Ok expected) p

let reject src = ensure (rejects (fun () -> parse_and_check src)) ("accepted " ^ src)

let () =
  both "42"
    {|fun inspect[T](x:borrow T) => (r:Nat) do return 2 end
fun identity[T](x:T) => (r:T) do return x end
fun apply(f:affine fn(Nat)->Nat,n:Nat) => (r:Nat) do return f(n) end
fun main() => (r:Nat) do
    let f:affine fn(Nat)->Nat=fun(x)=>x+40
    let n=inspect(f)
    return apply(identity(f),n)
end
|};
  both "(42,42)"
    {|fun dup[T:Copy](x:T) => (r:(T,T)) do return (x,x) end
fun main() => (r:(Nat,Nat)) do return dup(42) end
|};
  both "5"
    {|fun make[T](x:T) => (r:affine fn()->T) do let f=fun()=>x return f end
fun main() => (r:Nat) do let f:affine fn()->Nat=fun()=>5 let next=make(f) return next()() end
|};
  both "42"
    {|fun main() => (r:Nat) do return handle e:Reader[Nat] in perform e.get()+1 with return x=>x get(k)=>do let f=fun()=>k(41) return f() end end end
|};
  both "([1,2,3],[42,2,3])"
    {|fun main() => (r:(Bytes,Bytes)) do let a:Bytes=[1,2,3] var b=a b:=update(b,0,42) return (a,b) end
|};
  both "42"
    {|type Box[A]=Box(A)
fun main() => (r:Nat) do let a:Box[affine fn()->Nat]=Box(fun()=>42) return match a with Box(f)=>f() end end
|};
  both "42"
    {|fun main() => (r:Nat) do store q:affine fn()->Nat do let a:affine fn()->Nat=fun()=>42 storePush(q,a) let b=storeTake(q,0) return b() end end
|};
  both "42"
    {|fun apply(f:affine fn(Nat)->Nat) => (r:Nat) do return f(41) end
fun main() => (r:Nat) do return handle e:Reader[Nat] in perform e.get()+1 with return x=>x get(k)=>apply(k) end end
|};
  both "42"
    {|fun identity[T](x:T) => (r:T) do return x end
fun main() => (r:Nat) do return handle e:Reader[Nat] in perform e.get()+1 with return x=>x get(k)=>do let g=identity(k) return g(41) end end end
|};
  both "43"
    {|fun observe[T,n:Nat](xs:borrow Array[T,n]) => (r:Nat) do return size(xs) end
fun main() => (r:Nat) do let a:Array[affine fn()->Nat,1]=[fun()=>42] return observe(a)+a[0]() end
|};
  reject
    {|fun dup[T](x:T) => (r:(T,T)) do return (x,x) end
fun main() => (r:Nat) do let f:affine fn()->Nat=fun()=>5 let p=dup(f) return 1 end
|};
  reject
    {|fun dup[T:Copy](x:T) => (r:T) do return x end
fun main() => (r:Nat) do let f:affine fn()->Nat=fun()=>5 let p=dup(f) return 1 end
|};
  reject {|fun observe(f:borrow affine fn()->Nat) => (r:Nat) do return f() end
|};
  reject
    {|fun observe[T](f:borrow T) => (r:T) do return f end
fun main() => (r:Nat) do let f:affine fn()->Nat=fun()=>5 let g=observe(f) return g()+f() end
|};
  reject {|fun main() => (r:Nat) do let f:affine fn()->Nat=fun()=>3 return f()+f() end
|};
  reject
    {|fun main() => (r:Nat) do let a:Array[affine fn()->Nat,1]=[fun()=>42] return a[0]()+a[0]() end
|};
  reject
    {|fun main() => (r:Nat) do let f:affine fn()->Nat=fun()=>3 let g=fun()=>f() return g()+g() end
|};
  both "42"
    {|record Task do run:affine fn()->Nat end
fun inspect(task:borrow Task) => (r:Nat) do return 1 end
fun main() => (r:Nat) do
  let task=Task{run=fun()=>40}
  return inspect(task)+inspect(task)+task.run()
end|};
  reject
    {|record Task do run:affine fn()->Nat end
fun bad(task:borrow Task) => (r:Nat) do return task.run() end|};
  reject
    {|fun bad(f:affine fn()->Nat) => (r:Nat) do
      let g=fun()=>f()
      return f()+g()
  end|};
  reject {|fun bad(f:affine fn()->Nat) do
      while true do let v=f() end
  end|};
  reject {|fun bad(f:affine fn(Nat)->Nat) => (r:fn(Nat)->Nat) do return f end|};
  reject {|fun bad(f:affine fn()->Nat) do
      let xs=[f] let ys=xs[[0,0]]
  end|};
  reject
    {|type Task=Wrap(affine fn()->Nat)
fun bad(t:Task) => (r:Nat) do return match t with Wrap(f)=>f()+f() end end|};
  reject {|fun bad(f:affine fn()->Nat) do
      let t=(f,true) let a=t.0 let b=t.0
  end|};
  reject {|fun bad(f:affine fn()->Nat) => (r:Nat) do
      let g=fun()=>f()+f() return g()
  end|};
  reject
    {|fun dup[T](x:T) => (r:(T,T)) do return (x,x) end
fun helper[U](x:U) => (r:(U,U)) do return dup(x) end
fun bad(f:affine fn()->Nat) do let x=helper(f) end|};
  both "7"
    {|fun apply(f:affine fn(Nat)->Nat) => (r:Nat) do return f(3) end
fun main() => (r:Nat) do let f=fun(x:Nat)=>x+1 return apply(f)+f(2) end|};
  both "21"
    {|fun main() => (r:Nat) do
    var x:Nat=5
    let y=handle e:Reader[Nat] in perform e.get()+x with
      return i=>i
      get(k)=>do x:=10 let j=k return j(1) end
    end
    return x+y
end|};
  both "1"
    {|fun one[T](x:T) => (r:Nat) do store q:T do storePush(q,x) return storeSize(q) end end
fun main() => (r:Nat) do return one(42) end|};
  reject
    {|effect Positive do ask: () -> Nat resumes (unit,n) n>0 end
fun main() => (r:Nat) do
    return handle a:Positive in perform a.ask() with
      return i=>i ask(k)=>do let alias=k return alias(0) end
    end
end|};
  reject
    {|effect Escape do send: affine fn(Nat)->Nat -> ! end
fun bad[a:Escape]() => (r:Nat) effects {a} do
    return handle e:Reader[Nat] in perform e.get() with
      return n=>n get(k)=>perform a.send(k)
    end
end|};
  both "42"
    {|fun main() => (r:Nat) do
    return handle a:Reader[Nat] in perform a.get()+1 with
        return n=>n
        get(k)=>do let another=do return k end return another(41) end
    end
end|};
  reject
    {|fun bad(xs:Array[affine fn()->Nat,1]) => (r:Bool) do
    return forall f in xs. f()==f()
end|};
  both "2"
    {|fun count[T](x:T) => (n:Nat) do return size(tabulate([2],fun(i:Nat)=>x)) end
fun main() => (r:Nat) do return count(42) end|};
  reject
    {|fun count[T](x:T) => (n:Nat) do return size(tabulate([2],fun(i:Nat)=>x)) end
fun bad(f:affine fn()->Nat) => (n:Nat) do return count(f) end|};
  Printf.printf "%d affine function, Copy, borrow and MVS checks passed\n" !checks
