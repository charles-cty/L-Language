fun replace[m:Nat,n:Nat](input:Array[I64,m,n],first:I64,second:I64)
    => (result:Array[I64,m,n])
    requires m>=2
    requires n>=3
    ensures result[1,0]==first
    ensures result[0,2]==second
    ensures result[0,0]==input[0,0]
do
    return scatter(input,[(1,0),(0,2)],[first,second])
end

fun main() => (result:Array[I64,2,3]) do
    region temporary do
        let input=reshape([2,3],[3,7,11,13,17,19])
        return replace(input,23,29)
    end
end
