import "counter.l" as C

fn advance(value:Nat) returns (result:Nat)
    ensures result==value+1
do
    have C::read(C::make(value))==value by C::roundtrip(value)
    let counter=C::make(value)
    let next=C::increment(counter)
    return C::read(next)
end

fn main() returns (result:Nat)
    ensures result==42
do
    return advance(41)
end
