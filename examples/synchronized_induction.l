theorem sumOrder[n:Nat](left:Integer[n],right:Integer[n]):
    (forall i in iota(n). left[i]<=right[i]) implies sum(left)<=sum(right)
proof
    assume forall i in iota(n). left[i]<=right[i]
    induct (left,right) do
        case empty do
            show sum(left)<=sum(right) by arithmetic
        end
        case append do
            have sum(take(n-1,left))<=sum(take(n-1,right)) by induction
            have left[n-1]<=right[n-1] by arithmetic
            show sum(left)<=sum(right) by induction
        end
    end
end

fn orderedTotals[n:Nat](left:Nat[n],right:Nat[n]) returns(result:(Nat,Nat))
    requires forall i in iota(n). left[i]<=right[i]
    ensures result.0<=result.1
do
    have sum(left)<=sum(right) proof
        induct (left,right) do
            case empty do
                show sum(left)<=sum(right) by arithmetic
            end
            case append do
                have sum(take(n-1,left))<=sum(take(n-1,right)) by induction
                have left[n-1]<=right[n-1] by arithmetic
                show sum(left)<=sum(right) by induction
            end
        end
    end
    return (sum(left),sum(right))
end

fn main() returns(result:(Nat,Nat)) do
    return orderedTotals([1,3],[5,8])
end
