import "../stdlib/array_laws.l" as ArrayLaws

fun sumPositive[n: Nat](x: Array[Integer,n])
    => (s: Integer)
    ensures s == sum(compress(x > 0, x))
do
    have sum(compress(x>0,x))==sum(rank(max,(0,0))(0,x)) by ArrayLaws::positiveSum(x)
    return sum(rank(max,(0,0))(0, x))
end

fun main() => (r: Integer)
    ensures r == 6
do
    return sumPositive([-2,3,0,3])
end
