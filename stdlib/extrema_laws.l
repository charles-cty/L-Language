module ExtremaLaws

export theorem minimumBound[n:Nat](input:Array[Integer,n],index:Nat):
    index<n implies minimum(input)<=input[index]
proof
    assume index<n
    show minimum(input)<=input[index] by arithmetic
end

export theorem maximumBound[n:Nat](input:Array[Integer,n],index:Nat):
    index<n implies input[index]<=maximum(input)
proof
    assume index<n
    show input[index]<=maximum(input) by arithmetic
end

export theorem allNonnegative[n:Nat](input:Array[Integer,n]):
    n>0 implies (all(input>=0) iff minimum(input)>=0)
proof
    assume n>0
    show all(input>=0) iff minimum(input)>=0 by arithmetic
end

export theorem minTranslation[n:Nat](input:Array[Integer,n],offset:Integer):
    n>0 implies minimum(offset+input)==offset+minimum(input)
proof
    assume n>0
    show minimum(offset+input)==offset+minimum(input) by arithmetic
end

export theorem maxTranslation[n:Nat](input:Array[Integer,n],offset:Integer):
    n>0 implies maximum(offset+input)==offset+maximum(input)
proof
    assume n>0
    show maximum(offset+input)==offset+maximum(input) by arithmetic
end
