theorem positivePrefix[n:Nat](input:Integer[n],k:Nat):
    (forall i in iota(n). input[i]>=1) implies k<=n implies
    sum(take(k,input))>=toInteger(k)
proof
    assume forall i in iota(n). input[i]>=1
    assume k<=n
    induct k do
        case zero do
            show sum(take(k,input))>=toInteger(k) by arithmetic
        end
        case successor do
            have sum(take(k-1,input))>=toInteger(k-1) by induction
            have input[k-1]>=1 by arithmetic
            show sum(take(k,input))>=toInteger(k) by induction
        end
    end
end

theorem nonemptyPrefix(n:Nat): n>0 implies sum(iota(n))+1>=n
proof
    assume n>0
    induct n do
        case zero do
        end
        case successor do
            case n==1 do
                show sum(iota(n))+1>=n by arithmetic
            else
                have sum(iota(n-1))+1>=n-1 by induction
                show sum(iota(n))+1>=n by induction
            end
        end
    end
end

fn main() returns (result:Nat)
    ensures result==10
do
    return sum(iota(5))
end
