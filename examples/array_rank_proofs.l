import "../stdlib/array_rank_laws.l" as ArrayRank

theorem shifted[m:Nat,n:Nat](input:Array[Integer,m,n],offset:Integer):
    rank(fun(a,b)=>a+b,(1,0))(input,offset)==input+offset
proof
    show rank(fun(a,b)=>a+b,(1,0))(input,offset)==input+offset by ArrayRank::shiftRows(input,offset)
end

fun shiftRows[m:Nat,n:Nat](input:Array[Integer,m,n],offset:Array[Integer,m])
    => (result:Array[Integer,m,n])
    ensures result==tabulate([m,n],fun(i:(Nat,Nat))=>input[i.0,i.1]+offset[i.0])
do
    return rank(fun(row:Array[Integer,n],amount:Integer)=>row+amount,(1,0))(input,offset)
end

fun main() => (result:Array[I64,2,3]) do
    return rank(fun(a,b)=>a+b,(1,0))(reshape([2,3],[1,3,9,2,5,10]),[13,17])
end
