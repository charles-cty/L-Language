effect E do put: Nat -> Nat requires (n) n > 0 end
fun apply[r:Effect](f:fn()->Nat effects {|r}) => (out:Nat) effects {|r}
do return f() end
fun main() => (out:Nat) effects {}
do return handle s:E in
handle e:Reader[Nat] in apply(fun()=>perform e.get())
with return x=>x get()=>resume(perform s.put(0)) end
with return x=>x put(n)=>resume(n) end end
