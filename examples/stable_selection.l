fun selectLoop[n:Nat](mask:Array[Bool,n],input:Array[I64,n])
    => exists k:Nat. (result:Array[I64,k])
    effects {} ensures k<=n
    ensures result==compress(mask,input)
do
    buffer output:I64 capacity n do
        var i:Nat=0
        while i<n
            invariant i<=n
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

fun selectArray[n:Nat](mask:Array[Bool,n],input:Array[I64,n])
    => exists k:Nat. (result:Array[I64,k])
    effects {} ensures k<=n
    ensures result==compress(mask,input)
do
    return compress(mask,input)
end

fun main() => (result:(Array[I64,3],Array[I64,3])) do
    return (selectLoop([false,true,true,false,true],[19,-7,-7,23,5]),
            selectArray([false,true,true,false,true],[19,-7,-7,23,5]))
end
