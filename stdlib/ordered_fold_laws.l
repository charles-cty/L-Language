module OrderedFoldLaws

import "array_laws.l" as ArrayLaws

theorem negativeSum[n:Nat](xs:Array[Integer,n]):
    foldl(sub,toInteger(0),xs)==-foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs)
proof
    induct xs do
        case empty do
            show foldl(sub,toInteger(0),xs)==-foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs) by arithmetic
        end
        case append do
            have foldl(sub,toInteger(0),take(n-1,xs))==
                -foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(n-1,xs)) by induction
            show foldl(sub,toInteger(0),xs)==-foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs) by induction
        end
    end
end

export theorem subtractLeft[n:Nat](xs:Array[Integer,n]):foldl(sub,toInteger(0),xs)==-sum(xs)
proof
    have sum(xs)==foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs) by ArrayLaws::sumLeft(xs)
    have foldl(sub,toInteger(0),xs)==-foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs) by negativeSum(xs)
    show foldl(sub,toInteger(0),xs)==-sum(xs) by arithmetic
end
