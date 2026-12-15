module StructuredGrid

export record Cell do row:Nat,column:Nat,coordinates:Array[Nat,2] end

signature fun grid[m:Nat,n:Nat](shape:Array[Nat,m,n]) => (result:Array[Cell,m,n])
    ensures forall i in iota(m). forall j in iota(n).
        result[i,j].row==i and result[i,j].column==j
        and result[i,j].coordinates==[i,j]
end

fun grid[m:Nat,n:Nat](shape:Array[Nat,m,n]) => (result:Array[Cell,m,n]) do
    return tabulate([m,n],fun(index:(Nat,Nat))=>Cell{
        row=index.0,column=index.1,coordinates=[index.0,index.1]
    })
end
