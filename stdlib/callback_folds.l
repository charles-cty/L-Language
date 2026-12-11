module CallbackFolds

signature fn left(callback:(Nat,Nat)->Nat) returns(result:Nat)
    requires callback(0,3)==7
    requires callback(7,11)==19
    ensures result==19
end

signature fn right(callback:(Nat,Nat)->Nat) returns(result:Nat)
    requires callback(11,0)==7
    requires callback(3,7)==19
    ensures result==19
end

signature fn prefixes(callback:(Nat,Nat)->Nat) returns(result:Nat[3])
    requires callback(0,3)==7
    requires callback(7,11)==19
    ensures result==[0,7,19]
end

fn left(callback:(Nat,Nat)->Nat) returns(result:Nat) do
    return foldl(callback,0,[3,11])
end

fn right(callback:(Nat,Nat)->Nat) returns(result:Nat) do
    return foldr(callback,0,[3,11])
end

fn prefixes(callback:(Nat,Nat)->Nat) returns(result:Nat[3]) do
    return scanl(callback,0,[3,11])
end
