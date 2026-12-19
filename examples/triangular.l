module Triangular

signature
    fun total(n:Nat) => (r:Nat) effects {}
end
fun total(n:Nat) => (r:Nat) effects {} do
    return foldl(fun(acc:Nat,item:Nat)=>acc+item,0,iota(n))
end

rewrite theorem appendIndex(n:Nat): iota(n+1)==concat(iota(n),[n])
proof
    show iota(n+1)==concat(iota(n),[n]) by arithmetic
end

export rewrite theorem step(n:Nat): total(n+1)==total(n)+n
proof
    have iota(n+1)==concat(iota(n),[n]) by appendIndex(n)
    show total(n+1)==total(n)+n by arithmetic
end
