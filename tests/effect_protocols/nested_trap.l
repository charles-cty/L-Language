fun make() => (f:fn()->fn()->Nat effects {} effects {}) effects {}
do return fun()=>fun()=>1/0 end
fun main() => (out:Nat) effects {} do let f=make() let g=f() return g() end
