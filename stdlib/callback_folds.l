module CallbackFolds

signature fun left(callback:fn(Nat,Nat) -> Nat) => (result:Nat)
    requires callback(0,3)==7
    requires callback(7,11)==19
    ensures result==19
end

signature fun right(callback:fn(Nat,Nat) -> Nat) => (result:Nat)
    requires callback(11,0)==7
    requires callback(3,7)==19
    ensures result==19
end

signature fun prefixes(callback:fn(Nat,Nat) -> Nat) => (result:Array[Nat,3])
    requires callback(0,3)==7
    requires callback(7,11)==19
    ensures result==[0,7,19]
end

fun left(callback:fn(Nat,Nat) -> Nat) => (result:Nat) do
    return foldl(callback,0,[3,11])
end

fun right(callback:fn(Nat,Nat) -> Nat) => (result:Nat) do
    return foldr(callback,0,[3,11])
end

fun prefixes(callback:fn(Nat,Nat) -> Nat) => (result:Array[Nat,3]) do
    return scanl(callback,0,[3,11])
end
