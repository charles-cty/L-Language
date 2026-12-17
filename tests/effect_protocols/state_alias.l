effect Cell state c:Nat do
    put: Nat -> () resumes (n, unit) c == n modifies {}
    get: () -> Nat resumes (unit, v) v == old(c) and c == old(c) modifies {}
end
fun alias[a:Cell,b:Cell]() => (v:Nat) effects {a,b} ensures v == 1
do
    perform a.put(1)
    perform b.put(2)
    return perform a.get()
end
fun main() => (r:Nat) effects {} do
    return handle s:Cell state n=0 in alias[s,s]() with
        return x => x
        put(x) => do n:=x return resume(()) end
        get() => resume(n)
    end
end
