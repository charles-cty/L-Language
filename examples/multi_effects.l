effect Service[A] do
    read: () -> A resume tail_once
    adjust: A -> A resume tail_once
    stop: A -> ! resume never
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
        adjust(value) resume k=>resume k(value+7)
        read() resume k=>resume k(19)
    end
end
