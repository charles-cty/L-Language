import "../stdlib/structured_fold_laws.l" as Laws

theorem summary[n:Nat](input:Integer[n]):
    foldl(fn(acc:Laws::Summary,item:Integer)=>
        Laws::Summary{count=acc.count+1,amount=acc.amount+item},
        Laws::Summary{count=0,amount=toInteger(0)},input)
    ==Laws::Summary{count=n,amount=sum(input)}
proof
    show foldl(fn(acc:Laws::Summary,item:Integer)=>
        Laws::Summary{count=acc.count+1,amount=acc.amount+item},
        Laws::Summary{count=0,amount=toInteger(0)},input)
        ==Laws::Summary{count=n,amount=sum(input)} by Laws::summarize(input)
end

fn retain[n:Nat](input:Array[Bytes,n]) returns exists k:Nat.(result:Array[Nat[2],k])
    requires forall value in input. size(value)==2
    ensures size(result)==n+1
do
    return scanl(fn(acc:Nat[2],item:Nat[2])=>item,iota(2),input)
end

fn main() returns(result:Array[Nat[2],3])
    ensures result==[iota(2),iota(2),iota(2)]
do
    return scanl(fn(acc:Nat[2],item:Nat)=>iota(2),iota(2),[0,1])
end
