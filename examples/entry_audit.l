fun bounded(input:I64) => (result:I64)
    requires input>=-3
    requires input<=7
    ensures result==input
do
    return input
end

fun impossible(input:Integer) => (result:Integer)
    requires input>7
    requires input<3
    ensures result==0
do
    return 1
end

fun vectorEntry[n:Nat](input:Array[Integer,n])
    requires all(input>=0)
do
end

fun main() => (result:I64) do
    return bounded(2)
end
