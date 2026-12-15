import "../stdlib/multi_rank_laws.l" as MultiRank

theorem vectorDifference[n:Nat](left:Array[Integer,n],right:Array[Integer,n]):
    rank(sub,(0,0))(left,right)==left-right
proof
    show rank(sub,(0,0))(left,right)==left-right by MultiRank::difference(left,right)
end

fun difference[m:Nat,n:Nat](left:Array[Integer,m,n],right:Array[Integer,m,n])
    => (result:Array[Integer,m,n])
    ensures result==left-right
do
    return rank(sub,(0,0))(left,right)
end

fun offsetRows[m:Nat,n:Nat](input:Array[Integer,m,n],offset:Integer)
    => (result:Array[Integer,m])
    ensures forall i in iota(m).
        result[i]==sum(tabulate([n],fun(j:Nat)=>input[i,j]))+offset
do
    return rank(fun(row:Array[Integer,n],shift:Integer)=>sum(row)+shift,(1,0))(input,offset)
end

fun main() => (result:Array[I64,2,3]) do
    return rank(sub,(0,0))(reshape([2,3],[9,10,11,12,13,14]),1)
end
