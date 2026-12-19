module ArrayRankLaws

export theorem shiftRows[m:Nat,n:Nat](input:Array[Integer,m,n],offset:Integer):
    rank(fun(a,b)=>a+b,(1,0))(input,offset)==input+offset
proof
    show rank(fun(a,b)=>a+b,(1,0))(input,offset)==input+offset by arithmetic
end
