import "../stdlib/callback_grids.l" as Grids

fun main() => (result:Array[Nat,2,3])
    ensures forall i in iota(2). forall j in iota(3). result[i,j]==i*10+j+3
do
    let offset:Nat=3
    let coordinate=fun(index:(Nat,Nat))=>index.0*10+index.1+offset
    return Grids::direct(reshape([2,3],iota(6)),coordinate)
end
