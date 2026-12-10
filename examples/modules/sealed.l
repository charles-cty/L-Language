module Sealed

record Payload do amount:Nat end

export opaque record Counter do payload:Payload end

signature fn make(value:Nat) returns(result:Counter) end
signature fn read(counter:Counter) returns(result:Nat) end
signature fn increment(counter:Counter) returns(result:Counter) end

fn make(value:Nat) returns(result:Counter) do
    return Counter{payload=Payload{amount=value}}
end

fn read(counter:Counter) returns(result:Nat) do
    return counter.payload.amount
end

fn increment(counter:Counter) returns(result:Counter) do
    return Counter{payload=Payload{amount=counter.payload.amount+1}}
end
