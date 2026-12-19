import "triangular.l" as Triangle

theorem prefixTotal(n:Nat): Triangle::total(n)+3>=2*n
proof
    induct n do
        case zero do
            show Triangle::total(n)+3>=2*n by arithmetic
        end
        case successor do
            have Triangle::total(n-1)+3>=2*(n-1) by induction
            case n>=3 do
                show Triangle::total(n)+3>=2*n by induction
            else
                show Triangle::total(n)+3>=2*n by arithmetic
            end
        end
    end
end

theorem clamped(x:Integer): max(x,0)>=0
proof
    case x>=0 do
        show max(x,0)>=0 by arithmetic
    else
        show max(x,0)>=0 by arithmetic
    end
end

theorem present(n:Nat,k:Nat): k<n implies exists i in iota(n). i==k
proof
    assume k<n
    witness k
    show k==k by reflexivity
end

fun main() => (result:Nat) do
    return Triangle::total(5)
end
