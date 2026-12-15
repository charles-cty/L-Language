module Counter : Spec::COUNTER

import "counter_spec.l" as Spec

record Counter do
    value:Nat
    invariant value>=0
end

fun read(counter:Counter) => (result:Nat) do
    return counter.value
end

fun make(value:Nat) => (result:Counter) do
    return Counter{value=value}
end

fun increment(counter:Counter) => (result:Counter) do
    return Counter{value=counter.value+1}
end

theorem roundtrip(input:Nat):read(make(input))==input
proof
    show read(make(input))==input by arithmetic
end
