fun apply[r:Effect](f:fn()->Nat effects {|r}) => (out:Nat) effects {|r}
do return f() end
fun hide[e:Fail[Nat]]() => (v:Nat) effects {e} on e.fail(n) ensures false
do return apply(fun()=>perform e.fail(7)) end
fun main() => (out:Nat) effects {} ensures out==0
do return handle e:Fail[Nat] in hide[e]() with return x=>0 fail(n)=>n end end
