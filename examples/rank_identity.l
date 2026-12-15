fun identity[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m,n])
    ensures r==x
    ensures r==rank(fun(row:Array[I64,n])=>row,1)(x)
do
    return rank(fun(value:I64)=>value,0)(x)
end

fun main() => (r:Array[I64,2,3]) do
    return identity(reshape([2,3],[1,3,9,2,5,10]))
end
