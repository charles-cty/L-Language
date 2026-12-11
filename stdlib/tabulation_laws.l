module TabulationLaws

export theorem shiftMatrix[m:Nat,n:Nat](input:Integer[m,n]):
    tabulate([m,n],fn(index:(Nat,Nat))=>input[index.0,index.1]+3)==input+3
proof
    show tabulate([m,n],fn(index:(Nat,Nat))=>input[index.0,index.1]+3)==input+3
        by arithmetic
end
