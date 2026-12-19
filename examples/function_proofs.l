import "triangular.l" as Triangle

theorem prefixBound(n:Nat): Triangle::total(n)+3>=2*n
proof
    induct n do
        case zero do
            show Triangle::total(n)+3>=2*n by arithmetic
        end
        case successor do
            show Triangle::total(n)+3>=2*n by induction
        end
    end
end

fun bound(n:Nat) => (result:Nat)
    ensures result>=n*2
do
    have Triangle::total(n)+3>=2*n by prefixBound(n)
    return Triangle::total(n)+3
end

fun arrayBound[n:Nat](input:Array[Nat,n]) => (result:Array[Nat,n])
    ensures result==input+input
do
    have input+input==2*input by arithmetic
    return 2*input
end

fun main() => (result:Nat) do
    return bound(5)
end
