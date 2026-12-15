import "../stdlib/rank_laws.l" as Rank

theorem rows[m:Nat,n:Nat](input:Array[Integer,m,n]):
    forall i in iota(m).
        rank(sum,1)(input)[i]==sum(tabulate([n],fun(j:Nat)=>input[i,j]))
proof
    show forall i in iota(m).
        rank(sum,1)(input)[i]==sum(tabulate([n],fun(j:Nat)=>input[i,j]))
        by Rank::rowSums(input)
end

fun rowWidths[m:Nat,n:Nat](input:Array[I64,m,n]) => (widths:Array[Nat,m])
    ensures widths==tabulate([m],fun(i:Nat)=>n)
do
    return rank(size,1)(input)
end

fun main() => (result:Array[Nat,2]) do
    return rowWidths(reshape([2,3],[2,-1,4,0,3,-3]))
end
