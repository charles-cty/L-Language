fun make(xs:Bytes) => (f:fn()->Nat effects {}) effects {} do return fun()=>do let ys:Array[Nat,2]=xs size(ys) end end
fun main() => (out:Nat) effects {} do let f=make([1]) return f() end
