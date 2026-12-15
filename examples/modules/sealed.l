module Sealed

record Payload do amount:Nat end

export opaque record Counter do payload:Payload end

signature fun make(value:Nat) => (result:Counter) end
signature fun read(counter:Counter) => (result:Nat) end
signature fun increment(counter:Counter) => (result:Counter) end

fun make(value:Nat) => (result:Counter) do
    return Counter{payload=Payload{amount=value}}
end

fun read(counter:Counter) => (result:Nat) do
    return counter.payload.amount
end

fun increment(counter:Counter) => (result:Counter) do
    return Counter{payload=Payload{amount=counter.payload.amount+1}}
end
