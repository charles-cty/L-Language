fun makeOffset(amount:I64) => (result:Ranked[fn(I64) -> I64,0]) do
    region work do
        return rank(fun(value:I64)=>value-amount,0)
    end
end

fun apply[m:Nat,n:Nat](operation:Ranked[fn(I64) -> I64,0],input:Array[I64,m,n])
    => (result:Array[I64,m,n])
do
    return operation(input)
end

fun main() => (result:Array[I64,2,3]) do
    let subtract=makeOffset(7)
    let rowLengths:Ranked[fn(Bytes) -> Nat,1]=rank(size,1)
    let input:Array[I64,2,3]=reshape([2,3],[9,13,17,19,23,29])
    let lengths=rowLengths(reshape([2,3],[1,2,3,4,5,6]))
    return apply(subtract,input)
end
