module Multiset

// Multiplicity vector over [0,n). Zero denotes absence.
signature total fun empty(n:Nat) => exists k:Nat. (r:Array[Nat,k])
    ensures k==n
    ensures forall i in iota(k). r[i]==0
end
total fun empty(n:Nat) => exists k:Nat. (r:Array[Nat,k])
do return tabulate([n],fun(i:Nat)=>0) end

signature total fun count[n:Nat](m:Array[Nat,n],x:Nat) => (r:Nat)
    requires x<n
    ensures r==m[x]
end
total fun count[n:Nat](m:Array[Nat,n],x:Nat) => (r:Nat) do return m[x] end

signature total fun insert[n:Nat](m:Array[Nat,n],x:Nat) => (r:Array[Nat,n])
    requires x<n
    ensures r==update(m,x,m[x]+1)
end
total fun insert[n:Nat](m:Array[Nat,n],x:Nat) => (r:Array[Nat,n]) do return update(m,x,m[x]+1) end

signature total fun remove[n:Nat](m:Array[Nat,n],x:Nat) => (r:Array[Nat,n])
    requires x<n
    requires m[x]>0
    ensures r==update(m,x,m[x]-1)
end
total fun remove[n:Nat](m:Array[Nat,n],x:Nat) => (r:Array[Nat,n]) do return update(m,x,m[x]-1) end

signature total fun addCounts[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n])
    ensures r==a+b
end
total fun addCounts[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n]) do return a+b end

signature total fun cardinality[n:Nat](m:Array[Nat,n]) => (r:Nat)
    ensures r==sum(m)
end
total fun cardinality[n:Nat](m:Array[Nat,n]) => (r:Nat) do return sum(m) end

export theorem commute[n:Nat](a:Array[Nat,n],b:Array[Nat,n]): a+b==b+a
proof show a+b==b+a by auto end

// Union uses maximum multiplicity. addCounts uses addition.
signature total fun union[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n])
    ensures r==max(a,b)
end
total fun union[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n]) do return max(a,b) end

signature total fun intersect[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n])
    ensures r==min(a,b)
end
total fun intersect[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n]) do return min(a,b) end

signature total fun difference[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n])
    ensures r==a-min(a,b)
end
total fun difference[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n]) do return a-min(a,b) end
