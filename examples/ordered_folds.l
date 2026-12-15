theorem subtractLeft[n:Nat](input:Array[Integer,n]):
    foldl(sub,toInteger(0),input)==-sum(input)
proof
    induct input do
        case empty do
            show foldl(sub,toInteger(0),input)==-sum(input) by arithmetic
        end
        case append do
            have foldl(sub,toInteger(0),take(n-1,input))==-sum(take(n-1,input)) by induction
            show foldl(sub,toInteger(0),input)==-sum(input) by induction
        end
    end
end

fun main() => (result:(I64,I64,Array[I64,3]))
    ensures result==(-3,-1,[0,-1,-3])
do
    return (foldl(sub,0,[1,2]),foldr(sub,0,[1,2]),scanl(sub,0,[1,2]))
end
