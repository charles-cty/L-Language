theorem sumOrder[n:Nat](left:Array[Integer,n],right:Array[Integer,n]):
    (forall i in iota(n). left[i]<=right[i]) implies sum(left)<=sum(right)
proof
    assume forall i in iota(n). left[i]<=right[i]
    induct (left,right) by auto
end

fun orderedTotals[n:Nat](left:Array[Nat,n],right:Array[Nat,n]) => (result:(Nat,Nat))
    requires forall i in iota(n). left[i]<=right[i]
    ensures result.0<=result.1
do
    have sum(left)<=sum(right) proof
        induct (left,right) by auto
    end
    return (sum(left),sum(right))
end

fun main() => (result:(Nat,Nat)) do
    return orderedTotals([1,3],[5,8])
end
