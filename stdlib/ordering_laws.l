module OrderingLaws

export theorem definition[n:Nat](input:Array[Integer,n]):
    sorted(input) iff
        (forall i in iota(n). forall j in iota(n).
            i<j implies input[i]<=input[j])
proof
    show sorted(input) iff
        (forall i in iota(n). forall j in iota(n).
            i<j implies input[i]<=input[j]) by arithmetic
end

export theorem selected[n:Nat](input:Array[Integer,n],mask:Array[Bool,n]):
    sorted(input) implies sorted(compress(mask,input))
proof
    assume sorted(input)
    have forall i in iota(n). forall j in iota(n). i<j implies input[i]<=input[j] by arithmetic
    have forall i in iota(size(compress(mask,input))). forall j in iota(size(compress(mask,input))).
        i<j implies compress(mask,input)[i]<=compress(mask,input)[j] by arithmetic
    show sorted(compress(mask,input)) by arithmetic
end
