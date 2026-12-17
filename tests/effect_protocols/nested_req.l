effect E do put: Nat -> Nat requires (n) n > 0 end
fun make[e:E]() => (f:fn()->fn()->Nat effects {e} effects {e}) effects {}
do return fun()=>fun()=>perform e.put(0) end
fun main() => (out:Nat) effects {} do return handle e:E in do let f=make[e]() f()() end with return x=>x put(n)=>resume(n) end end
