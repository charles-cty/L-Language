// The checked machine-integer counterpart of row_totals.l.
fn rowTotals[m:Nat,n:Nat](a:I64[m,n]) returns (r:I64[m]) do
    return rank(sum,1)(a)
end

fn main() returns (r:I64[2]) do
    let a:I64[2,3] = reshape([2,3],[2,-1,4,0,3,-3])
    return rowTotals(a)
end
