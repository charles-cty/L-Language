module CallbackGrids

signature fn grid[m:Nat,n:Nat](shape:Nat[m,n],callback:(Nat,Nat)->Nat)
    returns(result:Nat[m,n])
    requires forall i in iota(m). forall j in iota(n). callback(i,j)==i*10+j+3
    ensures forall i in iota(m). forall j in iota(n). result[i,j]==i*10+j+3
end

fn grid[m:Nat,n:Nat](shape:Nat[m,n],callback:(Nat,Nat)->Nat)
    returns(result:Nat[m,n])
do
    return tabulate([m,n],fn(index:(Nat,Nat))=>callback(index.0,index.1))
end

signature fn direct[m:Nat,n:Nat](shape:Nat[m,n],callback:((Nat,Nat))->Nat)
    returns(result:Nat[m,n])
    requires forall i in iota(m). forall j in iota(n). callback((i,j))==i*10+j+3
    ensures forall i in iota(m). forall j in iota(n). result[i,j]==i*10+j+3
end

fn direct[m:Nat,n:Nat](shape:Nat[m,n],callback:((Nat,Nat))->Nat)
    returns(result:Nat[m,n])
do
    return tabulate([m,n],callback)
end
