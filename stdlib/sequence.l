module Sequence

// Finite, zero-based sequences. The length witness travels with the value.
signature fun length[A,n:Nat](xs:Array[A,n]) => (r:Nat)
    effects {} ensures r==n
end
fun length[A,n:Nat](xs:Array[A,n]) => (r:Nat) effects {} do return size(xs) end

signature fun at[A,n:Nat](xs:Array[A,n],i:Nat) => (r:A)
    effects {} requires i<n
end
fun at[A,n:Nat](xs:Array[A,n],i:Nat) => (r:A) effects {} do return xs[i] end

signature fun append[A,n:Nat](xs:Array[A,n],x:A) => exists k:Nat. (r:Array[A,k])
    effects {} ensures k==n+1
end
fun append[A,n:Nat](xs:Array[A,n],x:A) => exists k:Nat. (r:Array[A,k])
effects {} do return concat(xs,[x]) end

signature fun replace[A,n:Nat](xs:Array[A,n],i:Nat,x:A) => (r:Array[A,n])
    effects {} requires i<n
    ensures size(r)==n
end
fun replace[A,n:Nat](xs:Array[A,n],i:Nat,x:A) => (r:Array[A,n])
effects {} do return update(xs,i,x) end

signature fun slice[A,n:Nat](xs:Array[A,n],lo:Nat,hi:Nat) => exists k:Nat. (r:Array[A,k])
    effects {} requires lo<=hi and hi<=n
    ensures k==hi-lo
end
fun slice[A,n:Nat](xs:Array[A,n],lo:Nat,hi:Nat) => exists k:Nat. (r:Array[A,k])
effects {} do return drop(lo,take(hi,xs)) end

export theorem readAppend[n:Nat](xs:Array[Nat,n],x:Nat):
    concat(xs,[x])[n]==x
proof
    show concat(xs,[x])[n]==x by auto
end

export theorem readReplace[n:Nat](xs:Array[Nat,n],x:Nat,i:Nat,j:Nat):
    i<n implies j<n implies update(xs,i,x)[j]==(if i==j then x else xs[j] end)
proof
    assume i<n
    assume j<n
    show update(xs,i,x)[j]==(if i==j then x else xs[j] end) by auto
end

signature fun atNat[n:Nat](xs:Array[Nat,n],i:Nat) => (r:Nat)
    effects {} requires i<n
    ensures r==xs[i]
end
fun atNat[n:Nat](xs:Array[Nat,n],i:Nat) => (r:Nat) effects {} do return xs[i] end

signature fun appendNat[n:Nat](xs:Array[Nat,n],x:Nat) => exists k:Nat. (r:Array[Nat,k])
    effects {} ensures k==n+1
    ensures r==concat(xs,[x])
end
fun appendNat[n:Nat](xs:Array[Nat,n],x:Nat) => exists k:Nat. (r:Array[Nat,k])
effects {} do return concat(xs,[x]) end

signature fun replaceNat[n:Nat](xs:Array[Nat,n],i:Nat,x:Nat) => (r:Array[Nat,n])
    effects {} requires i<n
    ensures r==update(xs,i,x)
end
fun replaceNat[n:Nat](xs:Array[Nat,n],i:Nat,x:Nat) => (r:Array[Nat,n])
effects {} do return update(xs,i,x) end

signature fun sliceNat[n:Nat](xs:Array[Nat,n],lo:Nat,hi:Nat) => exists k:Nat. (r:Array[Nat,k])
    effects {} requires lo<=hi and hi<=n
    ensures k==hi-lo
    ensures r==drop(lo,take(hi,xs))
end
fun sliceNat[n:Nat](xs:Array[Nat,n],lo:Nat,hi:Nat) => exists k:Nat. (r:Array[Nat,k])
effects {} do return drop(lo,take(hi,xs)) end
