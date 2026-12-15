effect Reader[A] do
    get: () -> A
end

effect Fail[E] do
    fail: E -> !
end

fun main() => (r: I64) do
    let limit = handle config: Reader[I64] in
        max(3,perform config.get())
    with
        return value => value
        get() => resume(5)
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
