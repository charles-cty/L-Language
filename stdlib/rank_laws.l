module RankLaws

export theorem rowSums[m:Nat,n:Nat](input:Integer[m,n]):
    forall i in iota(m).
        rank(sum,1)(input)[i]==sum(tabulate([n],fn(j:Nat)=>input[i,j]))
proof
    show forall i in iota(m).
        rank(sum,1)(input)[i]==sum(tabulate([n],fn(j:Nat)=>input[i,j])) by arithmetic
end
