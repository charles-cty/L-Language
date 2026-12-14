import Counter as C

fn main() returns (result:Nat)
    ensures result==42
do
    have C::read(C::make(41))==41 by C::roundtrip(41)
    return C::read(C::increment(C::make(41)))
end
