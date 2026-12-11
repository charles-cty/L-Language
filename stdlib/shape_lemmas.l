module ShapeLemmas

export theorem length[A,n:Nat](values:Array[A,n]): size(values)==n
proof
    show size(values)==n by arithmetic
end

export theorem productLengths[A,B,m:Nat,n:Nat](values:(Array[A,m],Array[B,n])):
    size(values.0)+size(values.1)==m+n
proof
    show size(values.0)+size(values.1)==m+n by arithmetic
end

export theorem boundedPositions[A,n:Nat](values:Array[A,n]):
    forall i in iota(size(values)). i<n
proof
    show forall i in iota(size(values)). i<n by arithmetic
end
