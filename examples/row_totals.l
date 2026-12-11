fn rowTotals[m:Nat,n:Nat](a:Integer[m,n]) returns (r:Integer[m])
    ensures forall i in iota(m).
        r[i]==sum(tabulate([n],fn(j:Nat)=>a[i,j]))
do
    return rank(sum,1)(a)
end

fn main() returns (r:Integer[2]) do
    let a:Integer[2,3] = reshape([2,3],[2,-1,4,0,3,-3])
    return rowTotals(a)
end
