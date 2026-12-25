type Input = Missing | Value(Nat) | Invalid(String)

fun appendInput(output:borrow mut Buffer[Nat],input:Input) => (accepted:Bool)
    requires bufferLength(output)<bufferCapacity(output)
    ensures bufferCapacity(output)==old(bufferCapacity(output))
    ensures match input with
        Missing=>not accepted and bufferValues(output)==old(bufferValues(output))
        Value(value)=>accepted and bufferValues(output)==concat(old(bufferValues(output)),[value])
        Invalid(reason)=>not accepted and bufferValues(output)==old(bufferValues(output))
    end
do
    return match input with
        Value(value)=>tryAppend(output,[value])
        Invalid(reason)=>false
        Missing=>false
    end
end

fun requireInput[errors:Fail[String]](input:Input) => (result:Nat)
    effects { errors }
    ensures match input with Value(value)=>result==value Missing=>false Invalid(reason)=>false end
    on errors.fail(message) ensures match input with
        Missing=>message=="missing"
        Value(value)=>false
        Invalid(reason)=>message==reason
    end
do
    return match input with
        Missing=>perform errors.fail("missing")
        Invalid(reason)=>perform errors.fail(reason)
        Value(value)=>value
    end
end

fun main() => (result:Bytes)
    ensures result==[7,19]
do
    buffer output:Nat capacity 3 do
        assert appendInput(output,Value(7))
        assert not appendInput(output,Missing)
        assert appendInput(output,Value(19))
        return bufferValues(output)
    end
end
