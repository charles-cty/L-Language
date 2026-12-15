module Sequence

// Finite, zero-based sequences. The length witness travels with the value.
signature total fn length[A,n:Nat](xs:Array[A,n]) returns (r:Nat)
    ensures r==n
end
total fn length[A,n:Nat](xs:Array[A,n]) returns (r:Nat) do return size(xs) end

signature total fn at[A,n:Nat](xs:Array[A,n],i:Nat) returns (r:A)
    requires i<n
end
total fn at[A,n:Nat](xs:Array[A,n],i:Nat) returns (r:A) do return xs[i] end

signature total fn append[A,n:Nat](xs:Array[A,n],x:A) returns exists k:Nat. (r:Array[A,k])
    ensures k==n+1
end
total fn append[A,n:Nat](xs:Array[A,n],x:A) returns exists k:Nat. (r:Array[A,k])
do return concat(xs,[x]) end

signature total fn replace[A,n:Nat](xs:Array[A,n],i:Nat,x:A) returns (r:Array[A,n])
    requires i<n
    ensures size(r)==n
end
total fn replace[A,n:Nat](xs:Array[A,n],i:Nat,x:A) returns (r:Array[A,n])
do return update(xs,i,x) end

signature total fn slice[A,n:Nat](xs:Array[A,n],lo:Nat,hi:Nat) returns exists k:Nat. (r:Array[A,k])
    requires lo<=hi and hi<=n
    ensures k==hi-lo
end
total fn slice[A,n:Nat](xs:Array[A,n],lo:Nat,hi:Nat) returns exists k:Nat. (r:Array[A,k])
do return drop(lo,take(hi,xs)) end

export theorem readAppend[n:Nat](xs:Nat[n],x:Nat):
    concat(xs,[x])[n]==x
proof
    show concat(xs,[x])[n]==x by auto
end

export theorem readReplace[n:Nat](xs:Nat[n],x:Nat,i:Nat,j:Nat):
    i<n implies j<n implies update(xs,i,x)[j]==(if i==j then x else xs[j] end)
proof
    assume i<n
    assume j<n
    show update(xs,i,x)[j]==(if i==j then x else xs[j] end) by auto
end

signature total fn atNat[n:Nat](xs:Nat[n],i:Nat) returns (r:Nat)
    requires i<n
    ensures r==xs[i]
end
total fn atNat[n:Nat](xs:Nat[n],i:Nat) returns (r:Nat) do return xs[i] end

signature total fn appendNat[n:Nat](xs:Nat[n],x:Nat) returns exists k:Nat. (r:Nat[k])
    ensures k==n+1
    ensures r==concat(xs,[x])
end
total fn appendNat[n:Nat](xs:Nat[n],x:Nat) returns exists k:Nat. (r:Nat[k])
do return concat(xs,[x]) end

signature total fn replaceNat[n:Nat](xs:Nat[n],i:Nat,x:Nat) returns (r:Nat[n])
    requires i<n
    ensures r==update(xs,i,x)
end
total fn replaceNat[n:Nat](xs:Nat[n],i:Nat,x:Nat) returns (r:Nat[n])
do return update(xs,i,x) end

signature total fn sliceNat[n:Nat](xs:Nat[n],lo:Nat,hi:Nat) returns exists k:Nat. (r:Nat[k])
    requires lo<=hi and hi<=n
    ensures k==hi-lo
    ensures r==drop(lo,take(hi,xs))
end
total fn sliceNat[n:Nat](xs:Nat[n],lo:Nat,hi:Nat) returns exists k:Nat. (r:Nat[k])
do return drop(lo,take(hi,xs)) end
