total fn selectLoop[n:Nat](mask:Bool[n],input:I64[n])
    returns exists k:Nat. (result:I64[k])
    ensures k<=n
    ensures result==compress(mask,input)
do
    buffer output:I64 capacity n do
        var i:Nat=0
        while i<n
            invariant i<=n
            invariant bufferCapacity(output)==n
            invariant bufferValues(output)==compress(take(i,mask),take(i,input))
            decreases n-i
        do
            if mask[i] then
                assert tryAppend(output,[input[i]])
            end
            i:=i+1
        end
        return bufferValues(output)
    end
end

total fn selectArray[n:Nat](mask:Bool[n],input:I64[n])
    returns exists k:Nat. (result:I64[k])
    ensures k<=n
    ensures result==compress(mask,input)
do
    return compress(mask,input)
end

fn main() returns(result:(I64[3],I64[3])) do
    return (selectLoop([false,true,true,false,true],[19,-7,-7,23,5]),
            selectArray([false,true,true,false,true],[19,-7,-7,23,5]))
end
