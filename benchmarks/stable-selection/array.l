total fn select[n:Nat](mask:Bool[n],input:I64[n])
    returns exists k:Nat. (result:I64[k])
    ensures k<=n
    ensures result==compress(mask,input)
do
    return compress(mask,input)
end

fn main() returns(result:I64) do
    let input=map(fn(i:Nat)=>if i<64 then 7 else 19 end,iota(128))
    let mask=boolOr(iota(128)<17,iota(128)>=91)
    var checksum:I64=0
    var iteration:Nat=0
    while iteration<16 do
        let unpack (length,selected)=select(mask,input)
        checksum:=checksum+sum(selected)
        iteration:=iteration+1
    end
    return checksum
end
