module Set

// A characteristic vector over the finite universe [0,n).
signature total fun empty(n:Nat) => exists k:Nat. (r:Array[Bool,k])
    ensures k==n
    ensures forall i in iota(k). not r[i]
end
total fun empty(n:Nat) => exists k:Nat. (r:Array[Bool,k])
do return tabulate([n],fun(i:Nat)=>false) end

signature total fun contains[n:Nat](s:Array[Bool,n],x:Nat) => (r:Bool)
    ensures r iff (x<n and s[x])
end
total fun contains[n:Nat](s:Array[Bool,n],x:Nat) => (r:Bool)
do return x<n and s[x] end

signature total fun insert[n:Nat](s:Array[Bool,n],x:Nat) => (r:Array[Bool,n])
    requires x<n
    ensures r==update(s,x,true)
end
total fun insert[n:Nat](s:Array[Bool,n],x:Nat) => (r:Array[Bool,n]) do return update(s,x,true) end

signature total fun remove[n:Nat](s:Array[Bool,n],x:Nat) => (r:Array[Bool,n])
    requires x<n
    ensures r==update(s,x,false)
end
total fun remove[n:Nat](s:Array[Bool,n],x:Nat) => (r:Array[Bool,n]) do return update(s,x,false) end

signature total fun union[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n])
    ensures r==boolOr(a,b)
end
total fun union[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n]) do return boolOr(a,b) end

signature total fun intersect[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n])
    ensures r==boolAnd(a,b)
end
total fun intersect[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n]) do return boolAnd(a,b) end

signature total fun difference[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n])
    ensures r==boolAnd(a,boolNot(b))
end
total fun difference[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n])
do return boolAnd(a,boolNot(b)) end

signature total fun subset[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Bool)
    ensures r iff (forall i in iota(n). a[i] implies b[i])
end
total fun subset[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Bool)
do return forall i in iota(n). a[i] implies b[i] end

export theorem idempotent[n:Nat](s:Array[Bool,n]): boolOr(s,s)==s
proof show boolOr(s,s)==s by auto end

signature total fun cardinality[n:Nat](s:Array[Bool,n]) => (r:Nat)
    ensures r==size(compress(s,iota(n)))
    ensures r<=n
end
total fun cardinality[n:Nat](s:Array[Bool,n]) => (r:Nat)
do return size(compress(s,iota(n))) end
