import "../stdlib/multi_rank_laws.l" as MultiRank

theorem vectorDifference[n:Nat](left:Integer[n],right:Integer[n]):
    rank(sub,(0,0))(left,right)==left-right
proof
    show rank(sub,(0,0))(left,right)==left-right by MultiRank::difference(left,right)
end

fn difference[m:Nat,n:Nat](left:Integer[m,n],right:Integer[m,n])
    returns(result:Integer[m,n])
    ensures result==left-right
do
    return rank(sub,(0,0))(left,right)
end

fn offsetRows[m:Nat,n:Nat](input:Integer[m,n],offset:Integer)
    returns(result:Integer[m])
    ensures forall i in iota(m).
        result[i]==sum(tabulate([n],fn(j:Nat)=>input[i,j]))+offset
do
    return rank(fn(row:Integer[n],shift:Integer)=>sum(row)+shift,(1,0))(input,offset)
end

fn main() returns(result:I64[2,3]) do
    return rank(sub,(0,0))(reshape([2,3],[9,10,11,12,13,14]),1)
end
