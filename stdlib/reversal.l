module Reversal

export theorem length[A,n:Nat](values:Array[A,n]):size(reverse(values))==n
proof
    show size(reverse(values))==n by arithmetic
end

export theorem prefix[n:Nat](values:I64[n],count:Nat):
    count<=n implies take(count,reverse(values))==reverse(drop(n-count,values))
proof
    assume count<=n
    show take(count,reverse(values))==reverse(drop(n-count,values)) by arithmetic
end

signature fn reversed[n:Nat](values:I64[n]) returns(result:I64[n])
    ensures size(result)==n
    ensures reverse(result)==values
    ensures forall i in iota(n).result[i]==values[n-1-i]
end

fn reversed[n:Nat](values:I64[n]) returns(result:I64[n]) do
    return reverse(values)
end
