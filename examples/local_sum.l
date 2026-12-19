import "../stdlib/array_laws.l" as ArrayLaws

fun sumPositiveLoop[n: Nat](x: Array[Integer,n])
    => (r: Integer)
    ensures r == sum(rank(max,(0,0))(0,x))
do
    var i: Nat = 0
    var subtotal: Integer = 0
    while i < n
        invariant i <= n
        invariant subtotal == sum(rank(max,(0,0))(0,take(i,x)))
        decreases n - i
    do
        have sum(rank(max,(0,0))(0,take(i+1,x)))==
            sum(rank(max,(0,0))(0,take(i,x)))+max(0,x[i])
            by ArrayLaws::positivePrefixStep(x,i)
        subtotal := subtotal + max(0,x[i])
        i := i + 1
    end
    have i==n by arithmetic
    have take(i,x)==x by arithmetic
    have sum(rank(max,(0,0))(0,take(i,x)))==sum(rank(max,(0,0))(0,x)) by arithmetic
    return subtotal
end

fun main() => (r: Integer) do
    return sumPositiveLoop([-2,3,0,3])
end
