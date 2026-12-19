fun naturalTotal[n:Nat](xs:Array[Nat,n]) => (r:Nat) effects {} do
    return foldl(fun(acc:Nat,item:Nat)=>acc+item,0,xs)
end

theorem sumOrder[n:Nat](left:Array[Integer,n],right:Array[Integer,n]):
    (forall i in iota(n). left[i]<=right[i]) implies foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),left)<=foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),right)
proof
    assume forall i in iota(n). left[i]<=right[i]
    induct (left,right) by auto
end

fun orderedTotals[n:Nat](left:Array[Nat,n],right:Array[Nat,n]) => (result:(Nat,Nat))
    requires forall i in iota(n). left[i]<=right[i]
    ensures result.0<=result.1
do
    have naturalTotal(left)<=naturalTotal(right) proof
        induct (left,right) by auto
    end
    return (naturalTotal(left),naturalTotal(right))
end

fun main() => (result:(Nat,Nat)) do
    return orderedTotals([1,3],[5,8])
end
