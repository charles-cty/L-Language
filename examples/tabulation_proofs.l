import "../stdlib/tabulation_laws.l" as Tabulation

theorem shifted[m:Nat,n:Nat](input:Integer[m,n]):
    tabulate([m,n],fn(index:(Nat,Nat))=>input[index.0,index.1]+3)==input+3
proof
    show tabulate([m,n],fn(index:(Nat,Nat))=>input[index.0,index.1]+3)==input+3
        by Tabulation::shiftMatrix(input)
end

fn coordinateGrid[m:Nat,n:Nat](shape:Nat[m,n],row:Nat,column:Nat)
    requires row<m
    requires column<n
    ensures tabulate([m,n],fn(index:(Nat,Nat))=>index.0*100+index.1)[row,column]
        ==row*100+column
do
end

fn rankZero() returns(result:I64[])
    ensures result[()]==7
do
    return tabulate([],fn(index:Unit)=>7)
end

fn main() returns(result:Nat[2,3])
    ensures result[1,2]==102
do
    return tabulate([2,3],fn(index:(Nat,Nat))=>index.0*100+index.1)
end
