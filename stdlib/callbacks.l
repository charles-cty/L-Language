module CallbackContracts

signature fn boundedValue(callback:Nat -> Nat,limit:Nat,index:Nat) returns(result:Nat)
    requires index<limit
    requires forall i in iota(limit). callback(i)==i+3
    ensures result==index+3
end

signature fn atLeast(callback:Nat -> Nat,limit:Nat,index:Nat) returns(result:Nat)
    requires index<limit
    requires forall i in iota(limit). callback(i)>=i+3
    ensures result>=index+3
end

signature fn collect[n:Nat](indices:Nat[n],callback:Nat -> Nat) returns(result:Nat[n])
    requires forall i in iota(n). callback(i)==i+3
    ensures forall i in iota(n). result[i]==i+3
end

signature fn shifted(offset:Nat) returns(result:Nat -> Nat)
    ensures forall i in iota(5). result(i)==i+offset
end

fn boundedValue(callback:Nat -> Nat,limit:Nat,index:Nat) returns(result:Nat) do
    return callback(index)
end

fn atLeast(callback:Nat -> Nat,limit:Nat,index:Nat) returns(result:Nat) do
    return callback(index)
end

fn collect[n:Nat](indices:Nat[n],callback:Nat -> Nat) returns(result:Nat[n]) do
    return tabulate([n],fn(i:Nat)=>callback(i))
end

fn shifted(offset:Nat) returns(result:Nat -> Nat) do
    return fn(i:Nat)=>i+offset
end
