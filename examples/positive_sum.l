fun sumPositive[n: Nat](x: Array[Integer,n])
    => (s: Integer)
    ensures s == sum(compress(x > 0, x))
do
    return sum(max(0, x))
end

fun main() => (r: Integer)
    ensures r == 6
do
    return sumPositive([-2,3,0,3])
end
