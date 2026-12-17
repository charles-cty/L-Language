fun make(xs:Bytes) => (f:fn()->Nat effects {}) effects {}
do return fun()=>do var ys:Bytes=xs ys:=[1,2] size(ys) end end
fun main() => (out:Nat) effects {} do let f=make([1]) return f() end
