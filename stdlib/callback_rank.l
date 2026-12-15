module CallbackRank

signature fun cells[m:Nat,n:Nat](input:Array[Nat,m,n],callback:fn(Array[Nat,n]) -> Nat)
    => (result:Array[Nat,m])
    requires forall i in iota(m).
        callback(tabulate([n],fun(j:Nat)=>input[i,j]))==n+7
    ensures forall i in iota(m). result[i]==n+7
end

fun cells[m:Nat,n:Nat](input:Array[Nat,m,n],callback:fn(Array[Nat,n]) -> Nat)
    => (result:Array[Nat,m])
do
    return rank(callback,1)(input)
end

signature fun paired[n:Nat](left:Array[Nat,n],right:Array[Nat,n],callback:fn(Nat,Nat) -> Nat)
    => (result:Array[Nat,n])
    requires forall i in iota(n). callback(left[i],right[i])==left[i]*3+right[i]
    ensures forall i in iota(n). result[i]==left[i]*3+right[i]
end

fun paired[n:Nat](left:Array[Nat,n],right:Array[Nat,n],callback:fn(Nat,Nat) -> Nat)
    => (result:Array[Nat,n])
do
    return rank(callback,(0,0))(left,right)
end
