module Multiset

// Multiplicity vector over [0,n). Zero denotes absence.
signature total fn empty(n:Nat) returns exists k:Nat. (r:Nat[k])
    ensures k==n
    ensures forall i in iota(k). r[i]==0
end
total fn empty(n:Nat) returns exists k:Nat. (r:Nat[k])
do return tabulate([n],fn(i:Nat)=>0) end

signature total fn count[n:Nat](m:Nat[n],x:Nat) returns (r:Nat)
    requires x<n
    ensures r==m[x]
end
total fn count[n:Nat](m:Nat[n],x:Nat) returns (r:Nat) do return m[x] end

signature total fn insert[n:Nat](m:Nat[n],x:Nat) returns (r:Nat[n])
    requires x<n
    ensures r==update(m,x,m[x]+1)
end
total fn insert[n:Nat](m:Nat[n],x:Nat) returns (r:Nat[n]) do return update(m,x,m[x]+1) end

signature total fn remove[n:Nat](m:Nat[n],x:Nat) returns (r:Nat[n])
    requires x<n
    requires m[x]>0
    ensures r==update(m,x,m[x]-1)
end
total fn remove[n:Nat](m:Nat[n],x:Nat) returns (r:Nat[n]) do return update(m,x,m[x]-1) end

signature total fn addCounts[n:Nat](a:Nat[n],b:Nat[n]) returns (r:Nat[n])
    ensures r==a+b
end
total fn addCounts[n:Nat](a:Nat[n],b:Nat[n]) returns (r:Nat[n]) do return a+b end

signature total fn cardinality[n:Nat](m:Nat[n]) returns (r:Nat)
    ensures r==sum(m)
end
total fn cardinality[n:Nat](m:Nat[n]) returns (r:Nat) do return sum(m) end

export theorem commute[n:Nat](a:Nat[n],b:Nat[n]): a+b==b+a
proof show a+b==b+a by auto end

// Union uses maximum multiplicity. addCounts uses addition.
signature total fn union[n:Nat](a:Nat[n],b:Nat[n]) returns (r:Nat[n])
    ensures r==max(a,b)
end
total fn union[n:Nat](a:Nat[n],b:Nat[n]) returns (r:Nat[n]) do return max(a,b) end

signature total fn intersect[n:Nat](a:Nat[n],b:Nat[n]) returns (r:Nat[n])
    ensures r==min(a,b)
end
total fn intersect[n:Nat](a:Nat[n],b:Nat[n]) returns (r:Nat[n]) do return min(a,b) end

signature total fn difference[n:Nat](a:Nat[n],b:Nat[n]) returns (r:Nat[n])
    ensures r==a-min(a,b)
end
total fn difference[n:Nat](a:Nat[n],b:Nat[n]) returns (r:Nat[n]) do return a-min(a,b) end
