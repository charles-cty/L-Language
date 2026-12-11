import "../stdlib/rank_laws.l" as Rank

theorem rows[m:Nat,n:Nat](input:Integer[m,n]):
    forall i in iota(m).
        rank(sum,1)(input)[i]==sum(tabulate([n],fn(j:Nat)=>input[i,j]))
proof
    show forall i in iota(m).
        rank(sum,1)(input)[i]==sum(tabulate([n],fn(j:Nat)=>input[i,j]))
        by Rank::rowSums(input)
end

fn rowWidths[m:Nat,n:Nat](input:I64[m,n]) returns(widths:Nat[m])
    ensures widths==tabulate([m],fn(i:Nat)=>n)
do
    return rank(size,1)(input)
end

fn main() returns(result:Nat[2]) do
    return rowWidths(reshape([2,3],[2,-1,4,0,3,-3]))
end
