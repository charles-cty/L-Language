module Set

// A characteristic vector over the finite universe [0,n).
signature total fn empty(n:Nat) returns exists k:Nat. (r:Bool[k])
    ensures k==n
    ensures forall i in iota(k). not r[i]
end
total fn empty(n:Nat) returns exists k:Nat. (r:Bool[k])
do return tabulate([n],fn(i:Nat)=>false) end

signature total fn contains[n:Nat](s:Bool[n],x:Nat) returns (r:Bool)
    ensures r iff (x<n and s[x])
end
total fn contains[n:Nat](s:Bool[n],x:Nat) returns (r:Bool)
do return x<n and s[x] end

signature total fn insert[n:Nat](s:Bool[n],x:Nat) returns (r:Bool[n])
    requires x<n
    ensures r==update(s,x,true)
end
total fn insert[n:Nat](s:Bool[n],x:Nat) returns (r:Bool[n]) do return update(s,x,true) end

signature total fn remove[n:Nat](s:Bool[n],x:Nat) returns (r:Bool[n])
    requires x<n
    ensures r==update(s,x,false)
end
total fn remove[n:Nat](s:Bool[n],x:Nat) returns (r:Bool[n]) do return update(s,x,false) end

signature total fn union[n:Nat](a:Bool[n],b:Bool[n]) returns (r:Bool[n])
    ensures r==boolOr(a,b)
end
total fn union[n:Nat](a:Bool[n],b:Bool[n]) returns (r:Bool[n]) do return boolOr(a,b) end

signature total fn intersect[n:Nat](a:Bool[n],b:Bool[n]) returns (r:Bool[n])
    ensures r==boolAnd(a,b)
end
total fn intersect[n:Nat](a:Bool[n],b:Bool[n]) returns (r:Bool[n]) do return boolAnd(a,b) end

signature total fn difference[n:Nat](a:Bool[n],b:Bool[n]) returns (r:Bool[n])
    ensures r==boolAnd(a,boolNot(b))
end
total fn difference[n:Nat](a:Bool[n],b:Bool[n]) returns (r:Bool[n])
do return boolAnd(a,boolNot(b)) end

signature total fn subset[n:Nat](a:Bool[n],b:Bool[n]) returns (r:Bool)
    ensures r iff (forall i in iota(n). a[i] implies b[i])
end
total fn subset[n:Nat](a:Bool[n],b:Bool[n]) returns (r:Bool)
do return forall i in iota(n). a[i] implies b[i] end

export theorem idempotent[n:Nat](s:Bool[n]): boolOr(s,s)==s
proof show boolOr(s,s)==s by auto end

signature total fn cardinality[n:Nat](s:Bool[n]) returns (r:Nat)
    ensures r==size(compress(s,iota(n)))
    ensures r<=n
end
total fn cardinality[n:Nat](s:Bool[n]) returns (r:Nat)
do return size(compress(s,iota(n))) end
