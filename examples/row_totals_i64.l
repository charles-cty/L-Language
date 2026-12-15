// The checked machine-integer counterpart of row_totals.l.
fun rowTotals[m:Nat,n:Nat](a:Array[I64,m,n]) => (r:Array[I64,m]) do
    return rank(sum,1)(a)
end

fun main() => (r:Array[I64,2]) do
    let a:Array[I64,2,3] = reshape([2,3],[2,-1,4,0,3,-3])
    return rowTotals(a)
end
