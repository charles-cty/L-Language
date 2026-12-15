import "../stdlib/callbacks.l" as Callbacks

fun empty() => (result:Array[Nat,0]) do
    return Callbacks::collect([],fun(i:Nat)=>1/0)
end

fun rows() => (result:Array[Nat,4])
    ensures result==[3,4,5,6]
do
    return Callbacks::collect(iota(4),fun(i:Nat)=>i+3)
end

fun main() => (result:Nat)
    ensures result>=13
do
    let callback=Callbacks::shifted(7)
    return Callbacks::boundedValue(fun(i:Nat)=>i+3,5,3)+Callbacks::atLeast(callback,5,4)
end
