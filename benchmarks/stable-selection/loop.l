fun select[n:Nat](mask:Array[Bool,n],input:Array[I64,n])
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

fun main() => (result:I64) do
    let input=map(fun(i:Nat)=>if i<64 then 7 else 19 end,iota(128))
    let mask=rank(boolOr,(0,0))(iota(128)<17,iota(128)>=91)
    var checksum:I64=0
    var iteration:Nat=0
    while iteration<16 do
        let unpack (length,selected)=select(mask,input)
        checksum:=checksum+sum(selected)
        iteration:=iteration+1
    end
    return checksum
end
