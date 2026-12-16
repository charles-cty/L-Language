open Harness

let () =
  List.iter
    (fun source -> ignore (parse_and_check source))
    [
      "fun main() => (r:Nat) do let f:fn(Nat)->Nat=fun(x)=>x+1 return f(2) end";
      "fun main(xs:Array[Nat,2]) => (r:Nat) do let ys=map(fun(x)=>x,xs) return ys[0] end";
      "fun use(f:fn(Nat)->Nat) => (r:Nat) do return f(1) end fun main() => (r:Nat) do return \
       use(fun(x)=>x+1) end";
      "fun f(x:Nat) => (r:Nat) do return g(x) end fun g(x:Nat) => (r:Nat) do return f(x) end";
    ];
  List.iter
    (fun source -> ensure (rejects (fun () -> parse_and_check source)) source)
    [
      "fun main() => (r:Nat) do let f=fun(x)=>x return f(2) end";
      "fun f(x) => (r:Nat) do return x end";
      "fun f() => (r:Bool) do let x:Nat=true return true end";
      "fun f[e:Reader[Nat]]() => (r:Nat) do return perform e.get() end";
      "fun f[e:Reader[Nat]]() => (r:Nat) do return g[e]() end fun g[e:Reader[Nat]]() => (r:Nat) \
       effects {e} do return perform e.get() end";
    ]
