fun configuredFloor[config:Reader[I64]](value:I64) => (result:I64)
    effects { config }
do
    return max(value,perform config.get())
end

fun firstOrFail[A,errors:Fail[String],n:Nat](values:Array[A,n]) => (result:A)
    effects { errors }
do
    if n==0 then
        return perform errors.fail("empty")
    else
        return values[0]
    end
end

fun main() => (result:Result[I64,String]) do
    return handle errors:Fail[String] in
        handle config:Reader[I64] in
            configuredFloor[config](firstOrFail[errors]([3,7]))
        with
            return value=>value
            get() resume k=>resume k(5)
        end
    with
        return value=>Ok(value)
        fail(message)=>Err(message)
    end
end
