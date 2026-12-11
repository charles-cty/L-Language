fn prefixBound(n:Nat) returns (result:Nat)
    ensures result>=2*n
do
    have sum(iota(n))+3>=2*n proof
        induct n do
            case zero do
                show sum(iota(n))+3>=2*n by arithmetic
            end
            case successor do
                have sum(iota(n-1))+3>=2*(n-1) by induction
                show sum(iota(n))+3>=2*n by induction
            end
        end
    end
    return sum(iota(n))+3
end

fn present(n:Nat,k:Nat) returns (result:Nat)
    requires k<n
    ensures result<n
do
    have exists i in iota(n). i==k proof
        have k+1>0 proof
            show k+1>0 by arithmetic
        end
        witness k
        show k==k by reflexivity
    end
    return k
end

fn main() returns (result:(Nat,Nat)) do
    return (prefixBound(5),present(4,3))
end
