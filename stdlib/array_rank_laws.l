module ArrayRankLaws

export theorem shiftRows[m:Nat,n:Nat](input:Array[Integer,m,n],offset:Integer):
    rank(add,(1,0))(input,offset)==input+offset
proof
    show rank(add,(1,0))(input,offset)==input+offset by arithmetic
end
