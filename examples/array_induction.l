fun naturalTotal[n:Nat](xs:Array[Nat,n]) => (r:Nat) effects {} do
    return foldl(fun(acc:Nat,item:Nat)=>acc+item,0,xs)
end

theorem sumLower[n:Nat](input:Array[Integer,n]):
    (forall value in input. value>=1) implies foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),input)>=toInteger(n)
proof
    assume forall value in input. value>=1
    induct input by auto
end

fun countBound[n:Nat](input:Array[Nat,n]) => (result:Nat)
    ensures result==n
do
    have size(input)==n proof
        induct input by auto
    end
    return size(input)
end

fun naturalLower[n:Nat](input:Array[Nat,n]) => (result:Nat)
    requires forall value in input. value>=1
    ensures result>=n
do
    have naturalTotal(input)>=n proof
        induct input by auto
    end
    return naturalTotal(input)
end

fun main() => (result:Nat) do
    return countBound([3,7,11])
end
