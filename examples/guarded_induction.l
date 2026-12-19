import "triangular.l" as Triangle

theorem positivePrefix[n:Nat](input:Array[Integer,n],k:Nat):
    (forall i in iota(n). input[i]>=1) implies k<=n implies
    foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(k,input))>=toInteger(k)
proof
    assume forall i in iota(n). input[i]>=1
    assume k<=n
    induct k by auto
end

theorem nonemptyPrefix(n:Nat): n>0 implies Triangle::total(n)+1>=n
proof
    assume n>0
    induct n do
        case zero do
        end
        case successor do
            case n==1 do
                show Triangle::total(n)+1>=n by arithmetic
            else
                have Triangle::total(n-1)+1>=n-1 by induction
                show Triangle::total(n)+1>=n by induction
            end
        end
    end
end

fun main() => (result:Nat)
    ensures result==10
do
    return foldl(fun(acc:Nat,item:Nat)=>acc+item,0,[0,1,2,3,4])
end
