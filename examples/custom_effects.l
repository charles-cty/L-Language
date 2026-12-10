effect Ask[A] do
    ask: A -> A resume tail_once
end

effect Stop[E] do
    stop: E -> Never resume never
end

fn request[service:Ask[Nat]](value:Nat) returns(result:Nat)
    effects {service}
do
    return perform service.ask(value)
end

fn main() returns(result:Nat) do
    let answer=handle service:Ask[Nat] in
        request[service](19)
    with
        return value=>value
        ask(input) resume k=>resume k(input+7)
    end
    return handle errors:Stop[Nat] in
        perform errors.stop(answer)
    with
        return value=>0
        stop(error)=>error+1
    end
end
