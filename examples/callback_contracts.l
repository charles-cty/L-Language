import "../stdlib/callbacks.l" as Callbacks

fn empty() returns(result:Nat[0]) do
    return Callbacks::collect([],fn(i:Nat)=>1/0)
end

fn rows() returns(result:Nat[4])
    ensures result==[3,4,5,6]
do
    return Callbacks::collect(iota(4),fn(i:Nat)=>i+3)
end

fn main() returns(result:Nat)
    ensures result>=13
do
    let callback=Callbacks::shifted(7)
    return Callbacks::boundedValue(fn(i:Nat)=>i+3,5,3)+Callbacks::atLeast(callback,5,4)
end
