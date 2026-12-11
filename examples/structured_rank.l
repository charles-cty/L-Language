import "../stdlib/structured_rank_laws.l" as RankLaws

theorem paired[n:Nat](input:Integer[n],offset:Integer):
    rank(fn(value:Integer,amount:Integer)=>RankLaws::Pair{first=value,second=value+amount},(0,0))(input,offset)
    ==tabulate([n],fn(i:Nat)=>RankLaws::Pair{first=input[i],second=input[i]+offset})
proof
    show rank(fn(value:Integer,amount:Integer)=>RankLaws::Pair{first=value,second=value+amount},(0,0))(input,offset)
        ==tabulate([n],fn(i:Nat)=>RankLaws::Pair{first=input[i],second=input[i]+offset})
        by RankLaws::pairValues(input,offset)
end

record Row do count:Nat,data:I64[3] end

fn rows[m:Nat](input:I64[m,3]) returns(result:Array[Row,m])
    ensures forall i in iota(m). result[i].count==3
    ensures forall i in iota(m). forall j in iota(3). result[i].data[j]==input[i,j]
do
    return rank(fn(cell:I64[3])=>Row{count=size(cell),data=cell},1)(input)
end

fn main() returns(result:Array[Row,2]) do
    return rows(reshape([2,3],[3,7,11,13,17,19]))
end
