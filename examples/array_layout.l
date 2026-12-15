fun roundTrip[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m,n])
    ensures r == x
do
    return transpose(transpose(x))
end

fun main() => (r:Array[I64,2,3]) do
    return roundTrip(reshape([2,3],[1,2,3,4,5,6]))
end
