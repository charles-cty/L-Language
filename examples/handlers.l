effect Reader[A] do
    get: Unit -> A resume tail_once
end

effect Fail[E] do
    fail: E -> Never resume never
end

fn main() returns (r: I64) do
    let limit = handle config: Reader[I64] in
        max(3,perform config.get())
    with
        return value => value
        get() resume k => resume k(5)
    end
    return handle errors: Fail[I64] in
        if limit < 10 then
            perform errors.fail(7)
        else
            100
        end
    with
        return value => value
        fail(code) => -code
    end
end
