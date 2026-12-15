module CallbackContracts

signature fun boundedValue(callback:fn(Nat) -> Nat,limit:Nat,index:Nat) => (result:Nat)
    requires index<limit
    requires forall i in iota(limit). callback(i)==i+3
    ensures result==index+3
end

signature fun atLeast(callback:fn(Nat) -> Nat,limit:Nat,index:Nat) => (result:Nat)
    requires index<limit
    requires forall i in iota(limit). callback(i)>=i+3
    ensures result>=index+3
end

signature fun collect[n:Nat](indices:Array[Nat,n],callback:fn(Nat) -> Nat) => (result:Array[Nat,n])
    requires forall i in iota(n). callback(i)==i+3
    ensures forall i in iota(n). result[i]==i+3
end

signature fun shifted(offset:Nat) => (result:fn(Nat) -> Nat)
    ensures forall i in iota(5). result(i)==i+offset
end

fun boundedValue(callback:fn(Nat) -> Nat,limit:Nat,index:Nat) => (result:Nat) do
    return callback(index)
end

fun atLeast(callback:fn(Nat) -> Nat,limit:Nat,index:Nat) => (result:Nat) do
    return callback(index)
end

fun collect[n:Nat](indices:Array[Nat,n],callback:fn(Nat) -> Nat) => (result:Array[Nat,n]) do
    return tabulate([n],fun(i:Nat)=>callback(i))
end

fun shifted(offset:Nat) => (result:fn(Nat) -> Nat) do
    return fun(i:Nat)=>i+offset
end
