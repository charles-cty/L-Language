module Multiset

// Multiplicity vector over [0,n). Zero denotes absence.
signature fun empty(n:Nat) => exists k:Nat. (r:Array[Nat,k])
    effects {} ensures k==n
    ensures forall i in iota(k). r[i]==0
end
fun empty(n:Nat) => exists k:Nat. (r:Array[Nat,k])
effects {} do return tabulate([n],fun(i:Nat)=>0) end

signature fun count[n:Nat](m:Array[Nat,n],x:Nat) => (r:Nat)
    effects {} requires x<n
    ensures r==m[x]
end
fun count[n:Nat](m:Array[Nat,n],x:Nat) => (r:Nat) effects {} do return m[x] end

signature fun insert[n:Nat](m:Array[Nat,n],x:Nat) => (r:Array[Nat,n])
    effects {} requires x<n
    ensures r==update(m,x,m[x]+1)
end
fun insert[n:Nat](m:Array[Nat,n],x:Nat) => (r:Array[Nat,n]) effects {} do return update(m,x,m[x]+1) end

signature fun remove[n:Nat](m:Array[Nat,n],x:Nat) => (r:Array[Nat,n])
    effects {} requires x<n
    requires m[x]>0
    ensures r==update(m,x,m[x]-1)
end
fun remove[n:Nat](m:Array[Nat,n],x:Nat) => (r:Array[Nat,n]) effects {} do return update(m,x,m[x]-1) end

signature fun addCounts[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n])
    effects {} ensures r==a+b
end
fun addCounts[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n]) effects {} do return a+b end

signature fun cardinality[n:Nat](m:Array[Nat,n]) => (r:Nat)
    effects {} ensures r==sum(m)
end
fun cardinality[n:Nat](m:Array[Nat,n]) => (r:Nat) effects {} do return sum(m) end

export theorem commute[n:Nat](a:Array[Nat,n],b:Array[Nat,n]): a+b==b+a
proof show a+b==b+a by auto end

// Union uses maximum multiplicity. addCounts uses addition.
signature fun union[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n])
    effects {} ensures r==max(a,b)
end
fun union[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n]) effects {} do return max(a,b) end

signature fun intersect[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n])
    effects {} ensures r==min(a,b)
end
fun intersect[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n]) effects {} do return min(a,b) end

signature fun difference[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n])
    effects {} ensures r==a-min(a,b)
end
fun difference[n:Nat](a:Array[Nat,n],b:Array[Nat,n]) => (r:Array[Nat,n]) effects {} do return a-min(a,b) end
