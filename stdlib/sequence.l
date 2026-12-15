module Sequence

// Finite, zero-based sequences. The length witness travels with the value.
signature total fun length[A,n:Nat](xs:Array[A,n]) => (r:Nat)
    ensures r==n
end
total fun length[A,n:Nat](xs:Array[A,n]) => (r:Nat) do return size(xs) end

signature total fun at[A,n:Nat](xs:Array[A,n],i:Nat) => (r:A)
    requires i<n
end
total fun at[A,n:Nat](xs:Array[A,n],i:Nat) => (r:A) do return xs[i] end

signature total fun append[A,n:Nat](xs:Array[A,n],x:A) => exists k:Nat. (r:Array[A,k])
    ensures k==n+1
end
total fun append[A,n:Nat](xs:Array[A,n],x:A) => exists k:Nat. (r:Array[A,k])
do return concat(xs,[x]) end

signature total fun replace[A,n:Nat](xs:Array[A,n],i:Nat,x:A) => (r:Array[A,n])
    requires i<n
    ensures size(r)==n
end
total fun replace[A,n:Nat](xs:Array[A,n],i:Nat,x:A) => (r:Array[A,n])
do return update(xs,i,x) end

signature total fun slice[A,n:Nat](xs:Array[A,n],lo:Nat,hi:Nat) => exists k:Nat. (r:Array[A,k])
    requires lo<=hi and hi<=n
    ensures k==hi-lo
end
total fun slice[A,n:Nat](xs:Array[A,n],lo:Nat,hi:Nat) => exists k:Nat. (r:Array[A,k])
do return drop(lo,take(hi,xs)) end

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

signature total fun atNat[n:Nat](xs:Array[Nat,n],i:Nat) => (r:Nat)
    requires i<n
    ensures r==xs[i]
end
total fun atNat[n:Nat](xs:Array[Nat,n],i:Nat) => (r:Nat) do return xs[i] end

signature total fun appendNat[n:Nat](xs:Array[Nat,n],x:Nat) => exists k:Nat. (r:Array[Nat,k])
    ensures k==n+1
    ensures r==concat(xs,[x])
end
total fun appendNat[n:Nat](xs:Array[Nat,n],x:Nat) => exists k:Nat. (r:Array[Nat,k])
do return concat(xs,[x]) end

signature total fun replaceNat[n:Nat](xs:Array[Nat,n],i:Nat,x:Nat) => (r:Array[Nat,n])
    requires i<n
    ensures r==update(xs,i,x)
end
total fun replaceNat[n:Nat](xs:Array[Nat,n],i:Nat,x:Nat) => (r:Array[Nat,n])
do return update(xs,i,x) end

signature total fun sliceNat[n:Nat](xs:Array[Nat,n],lo:Nat,hi:Nat) => exists k:Nat. (r:Array[Nat,k])
    requires lo<=hi and hi<=n
    ensures k==hi-lo
    ensures r==drop(lo,take(hi,xs))
end
total fun sliceNat[n:Nat](xs:Array[Nat,n],lo:Nat,hi:Nat) => exists k:Nat. (r:Array[Nat,k])
do return drop(lo,take(hi,xs)) end
