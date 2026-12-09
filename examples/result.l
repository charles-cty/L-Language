fn safeFirst[n:Nat](x:I64[n]) returns (r:Result[I64,I64]) do
    return handle errors:Fail[I64] in
        if n == 0 then perform errors.fail(1) else x[0] end
    with
        return value => Ok(value)
        fail(code) => Err(code)
    end
end

fn main() returns (r:I64) do
    let attempt:Result[I64,I64] = safeFirst([])
    return match attempt with
        Ok(value) => value
        Err(code) => -code
    end
end
