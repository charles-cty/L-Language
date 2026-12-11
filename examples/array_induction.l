theorem sumLower[n:Nat](input:Integer[n]):
    (forall value in input. value>=1) implies sum(input)>=toInteger(n)
proof
    assume forall value in input. value>=1
    induct input do
        case empty do
            show sum(input)>=toInteger(n) by arithmetic
        end
        case append do
            have sum(take(n-1,input))>=toInteger(n-1) by induction
            have input[n-1]>=1 by arithmetic
            show sum(input)>=toInteger(n) by induction
        end
    end
end

fn countBound[n:Nat](input:Nat[n]) returns(result:Nat)
    ensures result==n
do
    have size(input)==n proof
        induct input do
            case empty do
                show size(input)==n by arithmetic
            end
            case append do
                show size(input)==n by arithmetic
            end
        end
    end
    return size(input)
end

fn naturalLower[n:Nat](input:Nat[n]) returns(result:Nat)
    requires forall value in input. value>=1
    ensures result>=n
do
    have sum(input)>=n proof
        induct input do
            case empty do
                show sum(input)>=n by arithmetic
            end
            case append do
                have sum(take(n-1,input))>=n-1 by induction
                have input[n-1]>=1 by arithmetic
                show sum(input)>=n by induction
            end
        end
    end
    return sum(input)
end

fn main() returns(result:Nat) do
    return countBound([3,7,11])
end
