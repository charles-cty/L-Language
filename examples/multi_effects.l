effect Service[A] do
    read: () -> A
    adjust: A -> A
    stop: A -> !
end

fun transact[service:Service[Nat]]() => (result:Nat)
    effects {service}
do
    let initial=perform service.read()
    let adjusted=perform service.adjust(initial)
    return perform service.stop(adjusted)
end

fun main() => (result:Nat) do
    return handle service:Service[Nat] in
        transact[service]()
    with
        return value=>value
        stop(error)=>error+1
        adjust(value, k) =>k(value+7)
        read(k) =>k(19)
    end
end
