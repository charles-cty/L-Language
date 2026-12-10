fn makeOffset(amount:I64) returns (result:Ranked[I64 -> I64,0]) do
    region work do
        return rank(fn(value:I64)=>value-amount,0)
    end
end

fn apply[m:Nat,n:Nat](operation:Ranked[I64 -> I64,0],input:I64[m,n])
    returns (result:I64[m,n])
do
    return operation(input)
end

fn main() returns (result:I64[2,3]) do
    let subtract=makeOffset(7)
    let rowLengths:Ranked[Bytes -> Nat,1]=rank(size,1)
    let input:I64[2,3]=reshape([2,3],[9,13,17,19,23,29])
    let lengths=rowLengths(reshape([2,3],[1,2,3,4,5,6]))
    return apply(subtract,input)
end
