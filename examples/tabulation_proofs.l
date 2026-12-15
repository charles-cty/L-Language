import "../stdlib/tabulation_laws.l" as Tabulation

theorem shifted[m:Nat,n:Nat](input:Array[Integer,m,n]):
    tabulate([m,n],fun(index:(Nat,Nat))=>input[index.0,index.1]+3)==input+3
proof
    show tabulate([m,n],fun(index:(Nat,Nat))=>input[index.0,index.1]+3)==input+3
        by Tabulation::shiftMatrix(input)
end

fun coordinateGrid[m:Nat,n:Nat](shape:Array[Nat,m,n],row:Nat,column:Nat)
    requires row<m
    requires column<n
    ensures tabulate([m,n],fun(index:(Nat,Nat))=>index.0*100+index.1)[row,column]
        ==row*100+column
do
end

fun rankZero() => (result:Array[I64])
    ensures result[()]==7
do
    return tabulate([],fun(index:())=>7)
end

fun main() => (result:Array[Nat,2,3])
    ensures result[1,2]==102
do
    return tabulate([2,3],fun(index:(Nat,Nat))=>index.0*100+index.1)
end
