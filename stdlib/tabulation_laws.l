module TabulationLaws

export theorem shiftMatrix[m:Nat,n:Nat](input:Array[Integer,m,n]):
    tabulate([m,n],fun(index:(Nat,Nat))=>input[index.0,index.1]+3)==input+3
proof
    show tabulate([m,n],fun(index:(Nat,Nat))=>input[index.0,index.1]+3)==input+3
        by arithmetic
end
