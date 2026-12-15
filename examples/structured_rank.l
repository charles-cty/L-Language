import "../stdlib/structured_rank_laws.l" as RankLaws

theorem paired[n:Nat](input:Array[Integer,n],offset:Integer):
    rank(fun(value:Integer,amount:Integer)=>RankLaws::Pair{first=value,second=value+amount},(0,0))(input,offset)
    ==tabulate([n],fun(i:Nat)=>RankLaws::Pair{first=input[i],second=input[i]+offset})
proof
    show rank(fun(value:Integer,amount:Integer)=>RankLaws::Pair{first=value,second=value+amount},(0,0))(input,offset)
        ==tabulate([n],fun(i:Nat)=>RankLaws::Pair{first=input[i],second=input[i]+offset})
        by RankLaws::pairValues(input,offset)
end

record Row do count:Nat,data:Array[I64,3] end

fun rows[m:Nat](input:Array[I64,m,3]) => (result:Array[Row,m])
    ensures forall i in iota(m). result[i].count==3
    ensures forall i in iota(m). forall j in iota(3). result[i].data[j]==input[i,j]
do
    return rank(fun(cell:Array[I64,3])=>Row{count=size(cell),data=cell},1)(input)
end

fun main() => (result:Array[Row,2]) do
    return rows(reshape([2,3],[3,7,11,13,17,19]))
end
