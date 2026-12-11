import "../stdlib/array_rank_laws.l" as ArrayRank

theorem shifted[m:Nat,n:Nat](input:Integer[m,n],offset:Integer):
    rank(add,(1,0))(input,offset)==input+offset
proof
    show rank(add,(1,0))(input,offset)==input+offset by ArrayRank::shiftRows(input,offset)
end

fn shiftRows[m:Nat,n:Nat](input:Integer[m,n],offset:Integer[m])
    returns(result:Integer[m,n])
    ensures result==tabulate([m,n],fn(i:(Nat,Nat))=>input[i.0,i.1]+offset[i.0])
do
    return rank(fn(row:Integer[n],amount:Integer)=>row+amount,(1,0))(input,offset)
end

fn main() returns(result:I64[2,3]) do
    return rank(add,(1,0))(reshape([2,3],[1,3,9,2,5,10]),[13,17])
end
