fun total(n:Nat) => (r:Nat) effects {} do
    return foldl(fun(acc:Nat,item:Nat)=>acc+item,0,iota(n))
end

rewrite theorem appendIndex(n:Nat): iota(n+1)==concat(iota(n),[n])
proof
    show iota(n+1)==concat(iota(n),[n]) by arithmetic
end

rewrite theorem step(n:Nat): total(n+1)==total(n)+n
proof
    have iota(n+1)==concat(iota(n),[n]) by appendIndex(n)
    show total(n+1)==total(n)+n by arithmetic
end

fun prefixBound(n:Nat) => (result:Nat)
    ensures result>=2*n
do
    have total(n)+3>=2*n proof
        induct n do
            case zero do
                show total(n)+3>=2*n by arithmetic
            end
            case successor do
                have total(n-1)+3>=2*(n-1) by induction
                show total(n)+3>=2*n by induction
            end
        end
    end
    return total(n)+3
end

fun present(n:Nat,k:Nat) => (result:Nat)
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

fun main() => (result:(Nat,Nat)) do
    return (prefixBound(5),present(4,3))
end
