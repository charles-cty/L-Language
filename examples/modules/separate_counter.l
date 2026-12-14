module Counter

record Counter do
    value:Nat
    invariant value>=0
end

fn read(counter:Counter) returns (result:Nat) do
    assert true
    return counter.value
end

fn make(value:Nat) returns (result:Counter) do
    return Counter{value=value}
end

fn increment(counter:Counter) returns (result:Counter) do
    return Counter{value=counter.value+1}
end

theorem roundtrip(input:Nat):read(make(input))==input
proof
    show read(make(input))==input by arithmetic
end
