fn bounded(input:I64) returns(result:I64)
    requires input>=-3
    requires input<=7
    ensures result==input
do
    return input
end

fn impossible(input:Integer) returns(result:Integer)
    requires input>7
    requires input<3
    ensures result==0
do
    return 1
end

fn vectorEntry[n:Nat](input:Integer[n])
    requires all(input>=0)
do
end

fn main() returns(result:I64) do
    return bounded(2)
end
