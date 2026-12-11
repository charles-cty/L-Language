module CallbackRank

signature fn cells[m:Nat,n:Nat](input:Nat[m,n],callback:Nat[n]->Nat)
    returns(result:Nat[m])
    requires forall i in iota(m).
        callback(tabulate([n],fn(j:Nat)=>input[i,j]))==n+7
    ensures forall i in iota(m). result[i]==n+7
end

fn cells[m:Nat,n:Nat](input:Nat[m,n],callback:Nat[n]->Nat)
    returns(result:Nat[m])
do
    return rank(callback,1)(input)
end

signature fn paired[n:Nat](left:Nat[n],right:Nat[n],callback:(Nat,Nat)->Nat)
    returns(result:Nat[n])
    requires forall i in iota(n). callback(left[i],right[i])==left[i]*3+right[i]
    ensures forall i in iota(n). result[i]==left[i]*3+right[i]
end

fn paired[n:Nat](left:Nat[n],right:Nat[n],callback:(Nat,Nat)->Nat)
    returns(result:Nat[n])
do
    return rank(callback,(0,0))(left,right)
end
