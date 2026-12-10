total fn firstOrFail[errors:Fail[String],n:Nat](input:I64[n]) returns (result:I64)
    effects { errors }
    ensures n>0
    ensures n>0 implies result==input[0]
    fails message:String ensures n==0 and message=="empty"
do
    if n==0 then
        return perform errors.fail("empty")
    else
        return input[0]
    end
end

fn main() returns (result:I64)
    ensures result==7
do
    return handle errors:Fail[String] in
        firstOrFail[errors]([])
    with
        return value=>value
        fail(message)=>if message=="empty" then 7 else -1 end
    end
end
