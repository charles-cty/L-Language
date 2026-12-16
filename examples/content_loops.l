fun sequence(n:Nat) => exists k:Nat. (result:Array[Nat,k])
    effects {} ensures k==n
    ensures result==iota(n)
do
    buffer output:Nat capacity n do
        var i:Nat=0
        while i<n
            invariant i<=n
            invariant bufferValues(output)==iota(i)
            decreases n-i
        do
            assert tryAppend(output,[i])
            i:=i+1
        end
        return bufferValues(output)
    end
end

fun copy[n:Nat](input:Array[I64,n]) => (result:Array[I64,n])
    effects {} ensures result==input
do
    buffer output:I64 capacity n do
        var i:Nat=0
        while i<n
            invariant i<=n
            invariant bufferValues(output)==take(i,input)
            decreases n-i
        do
            assert tryAppend(output,[input[i]])
            i:=i+1
        end
        return bufferValues(output)
    end
end

fun main() => (result:(Array[Nat,4],Array[I64,4]))
    ensures result==([0,1,2,3],[19,-7,23,5])
do
    return (sequence(4),copy([19,-7,23,5]))
end
