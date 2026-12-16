module Map

// A finite partial function on [0,n). Absence carries no dummy value.
export type Entry[A] = Missing | Present(A)

signature fun get[A,n:Nat](m:Array[Entry[A],n],key:Nat) => (r:Entry[A])
    effects {} requires key<n
end
fun get[A,n:Nat](m:Array[Entry[A],n],key:Nat) => (r:Entry[A])
effects {} do return m[key] end

signature fun put[A,n:Nat](m:Array[Entry[A],n],key:Nat,x:A) => (r:Array[Entry[A],n])
    effects {} requires key<n
    ensures size(r)==n
end
fun put[A,n:Nat](m:Array[Entry[A],n],key:Nat,x:A) => (r:Array[Entry[A],n])
effects {} do return update(m,key,Present(x)) end

signature fun remove[A,n:Nat](m:Array[Entry[A],n],key:Nat) => (r:Array[Entry[A],n])
    effects {} requires key<n
    ensures size(r)==n
end
fun remove[A,n:Nat](m:Array[Entry[A],n],key:Nat) => (r:Array[Entry[A],n])
effects {} do return update(m,key,Missing) end

export theorem readWrite[n:Nat](m:Array[Entry[Nat],n],i:Nat,x:Nat):
    i<n implies update(m,i,Present(x))[i]==Present(x)
proof
    assume i<n
    show update(m,i,Present(x))[i]==Present(x) by auto
end

export theorem frame[n:Nat](m:Array[Entry[Nat],n],i:Nat,j:Nat,x:Nat):
    i<n implies j<n implies i!=j implies update(m,i,Present(x))[j]==m[j]
proof
    assume i<n
    assume j<n
    assume i!=j
    show update(m,i,Present(x))[j]==m[j] by auto
end

// Concrete values admit structural equality in contracts.
signature fun empty(n:Nat) => exists k:Nat. (r:Array[Entry[Nat],k])
    effects {} ensures k==n
    ensures forall i in iota(k). r[i]==Missing
end
fun empty(n:Nat) => exists k:Nat. (r:Array[Entry[Nat],k])
effects {} do return tabulate([n],fun(i:Nat)=>Missing) end

signature fun getNat[n:Nat](m:Array[Entry[Nat],n],key:Nat) => (r:Entry[Nat])
    effects {} requires key<n
    ensures r==m[key]
end
fun getNat[n:Nat](m:Array[Entry[Nat],n],key:Nat) => (r:Entry[Nat])
effects {} do return m[key] end

signature fun putNat[n:Nat](m:Array[Entry[Nat],n],key:Nat,x:Nat) => (r:Array[Entry[Nat],n])
    effects {} requires key<n
    ensures r==update(m,key,Present(x))
end
fun putNat[n:Nat](m:Array[Entry[Nat],n],key:Nat,x:Nat) => (r:Array[Entry[Nat],n])
effects {} do return update(m,key,Present(x)) end

signature fun removeNat[n:Nat](m:Array[Entry[Nat],n],key:Nat) => (r:Array[Entry[Nat],n])
    effects {} requires key<n
    ensures r==update(m,key,Missing)
end
fun removeNat[n:Nat](m:Array[Entry[Nat],n],key:Nat) => (r:Array[Entry[Nat],n])
effects {} do return update(m,key,Missing) end
