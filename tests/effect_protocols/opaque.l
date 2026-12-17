fun apply[r:Effect](f:fn()->Nat effects {|r}) => (out:Nat) effects {|r}
do return f() end
fun main() => (out:Nat) effects {}
do return handle e:Reader[Nat] in apply(fun()=>perform e.get())
with return x=>x get()=>resume(1/0) end end
