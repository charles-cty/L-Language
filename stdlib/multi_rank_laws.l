module MultiRankLaws

export theorem difference[n:Nat](left:Array[Integer,n],right:Array[Integer,n]):
    rank(sub,(0,0))(left,right)==left-right
proof
    show rank(sub,(0,0))(left,right)==left-right by arithmetic
end
