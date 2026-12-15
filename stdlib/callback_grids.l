module CallbackGrids

signature fun grid[m:Nat,n:Nat](shape:Array[Nat,m,n],callback:fn(Nat,Nat) -> Nat)
    => (result:Array[Nat,m,n])
    requires forall i in iota(m). forall j in iota(n). callback(i,j)==i*10+j+3
    ensures forall i in iota(m). forall j in iota(n). result[i,j]==i*10+j+3
end

fun grid[m:Nat,n:Nat](shape:Array[Nat,m,n],callback:fn(Nat,Nat) -> Nat)
    => (result:Array[Nat,m,n])
do
    return tabulate([m,n],fun(index:(Nat,Nat))=>callback(index.0,index.1))
end

signature fun direct[m:Nat,n:Nat](shape:Array[Nat,m,n],callback:fn((Nat,Nat)) -> Nat)
    => (result:Array[Nat,m,n])
    requires forall i in iota(m). forall j in iota(n). callback((i,j))==i*10+j+3
    ensures forall i in iota(m). forall j in iota(n). result[i,j]==i*10+j+3
end

fun direct[m:Nat,n:Nat](shape:Array[Nat,m,n],callback:fn((Nat,Nat)) -> Nat)
    => (result:Array[Nat,m,n])
do
    return tabulate([m,n],callback)
end
