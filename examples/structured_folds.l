import "../stdlib/structured_fold_laws.l" as Laws

theorem summary[n:Nat](input:Array[Integer,n]):
    foldl(fun(acc:Laws::Summary,item:Integer)=>
        Laws::Summary{count=acc.count+1,amount=acc.amount+item},
        Laws::Summary{count=0,amount=toInteger(0)},input)
    ==Laws::Summary{count=n,amount=sum(input)}
proof
    show foldl(fun(acc:Laws::Summary,item:Integer)=>
        Laws::Summary{count=acc.count+1,amount=acc.amount+item},
        Laws::Summary{count=0,amount=toInteger(0)},input)
        ==Laws::Summary{count=n,amount=sum(input)} by Laws::summarize(input)
end

fun retain[n:Nat](input:Array[Bytes,n]) => exists k:Nat.(result:Array[Array[Nat,2],k])
    requires forall value in input. size(value)==2
    ensures size(result)==n+1
do
    return scanl(fun(acc:Array[Nat,2],item:Array[Nat,2])=>item,iota(2),input)
end

fun main() => (result:Array[Array[Nat,2],3])
    ensures result==[iota(2),iota(2),iota(2)]
do
    return scanl(fun(acc:Array[Nat,2],item:Nat)=>iota(2),iota(2),[0,1])
end
