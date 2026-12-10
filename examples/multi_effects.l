effect Service[A] do
    read: Unit -> A resume tail_once
    adjust: A -> A resume tail_once
    stop: A -> Never resume never
end

fn transact[service:Service[Nat]]() returns(result:Nat)
    effects {service}
do
    let initial=perform service.read()
    let adjusted=perform service.adjust(initial)
    return perform service.stop(adjusted)
end

fn main() returns(result:Nat) do
    return handle service:Service[Nat] in
        transact[service]()
    with
        return value=>value
        stop(error)=>error+1
        adjust(value) resume k=>resume k(value+7)
        read() resume k=>resume k(19)
    end
end
