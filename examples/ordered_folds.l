import "../stdlib/ordered_fold_laws.l" as Folds

theorem subtractLeft[n:Nat](input:Array[Integer,n]): foldl(sub,toInteger(0),input)==-sum(input)
proof
    show foldl(sub,toInteger(0),input)==-sum(input) by Folds::subtractLeft(input)
end

fun main() => (result:(I64,I64,Array[I64,3]))
    ensures result==(-3,-1,[0,-1,-3])
do
    return (foldl(sub,0,[1,2]),foldr(sub,0,[1,2]),scanl(sub,0,[1,2]))
end
