module Set

// A characteristic vector over the finite universe [0,n).
signature fun empty(n:Nat) => exists k:Nat. (r:Array[Bool,k])
    effects {} ensures k==n
    ensures forall i in iota(k). not r[i]
end
fun empty(n:Nat) => exists k:Nat. (r:Array[Bool,k])
effects {} do return tabulate([n],fun(i:Nat)=>false) end

signature fun contains[n:Nat](s:Array[Bool,n],x:Nat) => (r:Bool)
    effects {} ensures r iff (x<n and s[x])
end
fun contains[n:Nat](s:Array[Bool,n],x:Nat) => (r:Bool)
effects {} do return x<n and s[x] end

signature fun insert[n:Nat](s:Array[Bool,n],x:Nat) => (r:Array[Bool,n])
    effects {} requires x<n
    ensures r==update(s,x,true)
end
fun insert[n:Nat](s:Array[Bool,n],x:Nat) => (r:Array[Bool,n]) effects {} do return update(s,x,true) end

signature fun remove[n:Nat](s:Array[Bool,n],x:Nat) => (r:Array[Bool,n])
    effects {} requires x<n
    ensures r==update(s,x,false)
end
fun remove[n:Nat](s:Array[Bool,n],x:Nat) => (r:Array[Bool,n]) effects {} do return update(s,x,false) end

signature fun union[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n])
    effects {} ensures r==tabulate([n],fun(i:Nat)=>a[i] or b[i])
end
fun union[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n]) effects {} do return tabulate([n],fun(i:Nat)=>a[i] or b[i]) end

signature fun intersect[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n])
    effects {} ensures r==tabulate([n],fun(i:Nat)=>a[i] and b[i])
end
fun intersect[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n]) effects {} do return tabulate([n],fun(i:Nat)=>a[i] and b[i]) end

signature fun difference[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n])
    effects {} ensures r==tabulate([n],fun(i:Nat)=>a[i] and not b[i])
end
fun difference[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Array[Bool,n])
effects {} do return tabulate([n],fun(i:Nat)=>a[i] and not b[i]) end

signature fun subset[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Bool)
    effects {} ensures r iff (forall i in iota(n). a[i] implies b[i])
end
fun subset[n:Nat](a:Array[Bool,n],b:Array[Bool,n]) => (r:Bool)
effects {} do return forall i in iota(n). a[i] implies b[i] end

export theorem idempotent[n:Nat](s:Array[Bool,n]): union(s,s)==s
proof show union(s,s)==s by auto end

signature fun cardinality[n:Nat](s:Array[Bool,n]) => (r:Nat)
    effects {} ensures r==size(compress(s,iota(n)))
    ensures r<=n
end
fun cardinality[n:Nat](s:Array[Bool,n]) => (r:Nat)
effects {} do return size(compress(s,iota(n))) end
