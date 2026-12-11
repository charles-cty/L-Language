module StructuredRankLaws

export record Pair do first:Integer,second:Integer end

export theorem pairValues[n:Nat](input:Integer[n],offset:Integer):
    rank(fn(value:Integer,amount:Integer)=>Pair{first=value,second=value+amount},(0,0))(input,offset)
    ==tabulate([n],fn(i:Nat)=>Pair{first=input[i],second=input[i]+offset})
proof
    show rank(fn(value:Integer,amount:Integer)=>Pair{first=value,second=value+amount},(0,0))(input,offset)
        ==tabulate([n],fn(i:Nat)=>Pair{first=input[i],second=input[i]+offset}) by arithmetic
end
