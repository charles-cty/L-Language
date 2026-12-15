fun rowTotals[m:Nat,n:Nat](a:Array[Integer,m,n]) => (r:Array[Integer,m])
    ensures forall i in iota(m).
        r[i]==sum(tabulate([n],fun(j:Nat)=>a[i,j]))
do
    return rank(sum,1)(a)
end

fun main() => (r:Array[Integer,2]) do
    let a:Array[Integer,2,3] = reshape([2,3],[2,-1,4,0,3,-3])
    return rowTotals(a)
end
