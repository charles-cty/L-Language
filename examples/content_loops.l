total fn sequence(n:Nat) returns exists k:Nat. (result:Nat[k])
    ensures k==n
    ensures result==iota(n)
do
    buffer output:Nat capacity n do
        var i:Nat=0
        while i<n
            invariant i<=n
            invariant bufferValues(output)==iota(i)
            invariant bufferCapacity(output)==n
            decreases n-i
        do
            assert tryAppend(output,[i])
            i:=i+1
        end
        return bufferValues(output)
    end
end

total fn copy[n:Nat](input:I64[n]) returns (result:I64[n])
    ensures result==input
do
    buffer output:I64 capacity n do
        var i:Nat=0
        while i<n
            invariant i<=n
            invariant bufferValues(output)==take(i,input)
            invariant bufferCapacity(output)==n
            decreases n-i
        do
            assert tryAppend(output,[input[i]])
            i:=i+1
        end
        return bufferValues(output)
    end
end

fn main() returns (result:(Nat[4],I64[4]))
    ensures result==([0,1,2,3],[19,-7,23,5])
do
    return (sequence(4),copy([19,-7,23,5]))
end
