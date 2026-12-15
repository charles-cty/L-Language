effect Ask do
    ask: () -> Nat
end

fun apply[r:Effect](f:fn() -> Nat effects {|r})
    => (result:Nat) effects {|r}
do
    return f()
end

fun main() => (result:Nat) do
    return handle service:Ask in
        apply(fun()=>perform service.ask())+2
    with
        return value=>value*3
        ask()=>resume(5)+1
    end
end
