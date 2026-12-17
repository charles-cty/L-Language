effect Store state cell:Nat do
    put: Nat -> ()
        requires (n) n <= 100
        resumes (n, unit) cell == n
        modifies {}
    get: () -> Nat
        resumes (unit, v) v == old(cell) and cell == old(cell)
        modifies {}
end

fun roundTrip[s:Store](n:Nat) => (out:Nat) effects {s}
    requires n <= 100
    ensures out == n
do
    perform s.put(n)
    return perform s.get()
end

fun main() => (out:Nat) effects {}
    ensures out == 7
do
    return handle s:Store state current = 0
        invariant current <= 100
        ensures (answer) answer <= 100
    in roundTrip[s](7) with
        return x => x
        put(n) => do current := n return resume(()) end
        get() => resume(current)
    end
end
