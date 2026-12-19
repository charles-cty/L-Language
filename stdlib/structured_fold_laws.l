module StructuredFoldLaws

import "array_laws.l" as ArrayLaws

export record Summary do
    count:Nat,
    amount:Integer
end

theorem summarizeLeft[n:Nat](input:Array[Integer,n]):
    foldl(fun(acc:Summary,item:Integer)=>
        Summary{count=acc.count+1,amount=acc.amount+item},
        Summary{count=0,amount=toInteger(0)},input)
    ==Summary{count=n,amount=foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),input)}
proof
    induct input do
        case empty do
            show foldl(fun(acc:Summary,item:Integer)=>
                Summary{count=acc.count+1,amount=acc.amount+item},
                Summary{count=0,amount=toInteger(0)},input)
                ==Summary{count=n,amount=foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),input)} by arithmetic
        end
        case append do
            have foldl(fun(acc:Summary,item:Integer)=>
                Summary{count=acc.count+1,amount=acc.amount+item},
                Summary{count=0,amount=toInteger(0)},take(n-1,input))
                ==Summary{count=n-1,amount=foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(n-1,input))} by induction
            show foldl(fun(acc:Summary,item:Integer)=>
                Summary{count=acc.count+1,amount=acc.amount+item},
                Summary{count=0,amount=toInteger(0)},input)
                ==Summary{count=n,amount=foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),input)} by induction
        end
    end
end

export theorem summarize[n:Nat](input:Array[Integer,n]):
    foldl(fun(acc:Summary,item:Integer)=>
        Summary{count=acc.count+1,amount=acc.amount+item},
        Summary{count=0,amount=toInteger(0)},input)
    ==Summary{count=n,amount=sum(input)}
proof
    have sum(input)==foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),input)
        by ArrayLaws::sumLeft(input)
    have foldl(fun(acc:Summary,item:Integer)=>
        Summary{count=acc.count+1,amount=acc.amount+item},
        Summary{count=0,amount=toInteger(0)},input)
        ==Summary{count=n,amount=foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),input)}
        by summarizeLeft(input)
    show foldl(fun(acc:Summary,item:Integer)=>
        Summary{count=acc.count+1,amount=acc.amount+item},
        Summary{count=0,amount=toInteger(0)},input)
        ==Summary{count=n,amount=sum(input)} by arithmetic
end
