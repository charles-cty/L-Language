module Map

// A finite partial function on [0,n). Absence carries no dummy value.
export type Entry[A] = Missing | Present(A)

signature total fn get[A,n:Nat](m:Array[Entry[A],n],key:Nat) returns (r:Entry[A])
    requires key<n
end
total fn get[A,n:Nat](m:Array[Entry[A],n],key:Nat) returns (r:Entry[A])
do return m[key] end

signature total fn put[A,n:Nat](m:Array[Entry[A],n],key:Nat,x:A) returns (r:Array[Entry[A],n])
    requires key<n
    ensures size(r)==n
end
total fn put[A,n:Nat](m:Array[Entry[A],n],key:Nat,x:A) returns (r:Array[Entry[A],n])
do return update(m,key,Present(x)) end

signature total fn remove[A,n:Nat](m:Array[Entry[A],n],key:Nat) returns (r:Array[Entry[A],n])
    requires key<n
    ensures size(r)==n
end
total fn remove[A,n:Nat](m:Array[Entry[A],n],key:Nat) returns (r:Array[Entry[A],n])
do return update(m,key,Missing) end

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
signature total fn empty(n:Nat) returns exists k:Nat. (r:Array[Entry[Nat],k])
    ensures k==n
    ensures forall i in iota(k). r[i]==Missing
end
total fn empty(n:Nat) returns exists k:Nat. (r:Array[Entry[Nat],k])
do return tabulate([n],fn(i:Nat)=>Missing) end

signature total fn getNat[n:Nat](m:Array[Entry[Nat],n],key:Nat) returns (r:Entry[Nat])
    requires key<n
    ensures r==m[key]
end
total fn getNat[n:Nat](m:Array[Entry[Nat],n],key:Nat) returns (r:Entry[Nat])
do return m[key] end

signature total fn putNat[n:Nat](m:Array[Entry[Nat],n],key:Nat,x:Nat) returns (r:Array[Entry[Nat],n])
    requires key<n
    ensures r==update(m,key,Present(x))
end
total fn putNat[n:Nat](m:Array[Entry[Nat],n],key:Nat,x:Nat) returns (r:Array[Entry[Nat],n])
do return update(m,key,Present(x)) end

signature total fn removeNat[n:Nat](m:Array[Entry[Nat],n],key:Nat) returns (r:Array[Entry[Nat],n])
    requires key<n
    ensures r==update(m,key,Missing)
end
total fn removeNat[n:Nat](m:Array[Entry[Nat],n],key:Nat) returns (r:Array[Entry[Nat],n])
do return update(m,key,Missing) end
