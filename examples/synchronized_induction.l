theorem sumOrder[n:Nat](left:Integer[n],right:Integer[n]):
    (forall i in iota(n). left[i]<=right[i]) implies sum(left)<=sum(right)
proof
    assume forall i in iota(n). left[i]<=right[i]
    induct (left,right) by auto
end

fn orderedTotals[n:Nat](left:Nat[n],right:Nat[n]) returns(result:(Nat,Nat))
    requires forall i in iota(n). left[i]<=right[i]
    ensures result.0<=result.1
do
    have sum(left)<=sum(right) proof
        induct (left,right) by auto
    end
    return (sum(left),sum(right))
end

fn main() returns(result:(Nat,Nat)) do
    return orderedTotals([1,3],[5,8])
end
