module StructuredFoldLaws

export record Summary do
    count:Nat,
    amount:Integer
end

export theorem summarize[n:Nat](input:Array[Integer,n]):
    foldl(fun(acc:Summary,item:Integer)=>
        Summary{count=acc.count+1,amount=acc.amount+item},
        Summary{count=0,amount=toInteger(0)},input)
    ==Summary{count=n,amount=sum(input)}
proof
    induct input do
        case empty do
            show foldl(fun(acc:Summary,item:Integer)=>
                Summary{count=acc.count+1,amount=acc.amount+item},
                Summary{count=0,amount=toInteger(0)},input)
                ==Summary{count=n,amount=sum(input)} by arithmetic
        end
        case append do
            have foldl(fun(acc:Summary,item:Integer)=>
                Summary{count=acc.count+1,amount=acc.amount+item},
                Summary{count=0,amount=toInteger(0)},take(n-1,input))
                ==Summary{count=n-1,amount=sum(take(n-1,input))} by induction
            show foldl(fun(acc:Summary,item:Integer)=>
                Summary{count=acc.count+1,amount=acc.amount+item},
                Summary{count=0,amount=toInteger(0)},input)
                ==Summary{count=n,amount=sum(input)} by induction
        end
    end
end
