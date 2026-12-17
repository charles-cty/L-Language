fun make() => (f:fn()->Nat effects {}) effects {}
do return fun()=>make()() end
fun main() => (out:Nat) effects {} do let f=make() return f() end
