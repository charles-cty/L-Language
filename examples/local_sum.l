fun sumPositiveLoop[n: Nat](x: Array[Integer,n])
    => (r: Integer)
    ensures r == sum(max(0,x))
do
    var i: Nat = 0
    var subtotal: Integer = 0
    while i < n
        invariant i <= n
        invariant subtotal == sum(max(0,take(i,x)))
        decreases n - i
    do
        subtotal := subtotal + max(0,x[i])
        i := i + 1
    end
    return subtotal
end

fun main() => (r: Integer) do
    return sumPositiveLoop([-2,3,0,3])
end
