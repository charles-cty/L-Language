module Ordering

signature fun grade[T:Ord,n:Nat](xs:Array[T,n]) => (r:Array[Nat,n]) effects {}
    requires lawfulOrder(xs)
    ensures forall a in iota(n). r[a]<n
    ensures forall a in iota(n). forall b in iota(n). a!=b implies r[a]!=r[b]
    ensures forall a in iota(n). forall b in iota(n). a<b implies not (xs[r[b]]<xs[r[a]])
end

signature fun sort[T:Ord,n:Nat](xs:Array[T,n]) => (r:Array[T,n]) effects {}
    requires lawfulOrder(xs)
    ensures sorted(r)
end

// Partition the comparisons by whether either position is the inserted item.
theorem insertionOrder[n:Nat](perm:Array[Nat,n],positions:Array[Nat,n],i:Nat,j:Nat,less:fn(Nat,Nat)->Bool effects {}):
    (j<=i and i<n) implies
    (forall a in iota(n). perm[a]<n) implies
    (forall a in iota(n). positions[a]<n) implies
    positions[j]==i implies
    (forall a in iota(n). a<j implies positions[a]<j) implies
    (forall b in iota(n). j<b and b<=i implies j<=positions[b] and positions[b]<i) implies
    (forall a in iota(n). forall b in iota(n). a<b and b<=i and a!=j and b!=j implies
        positions[a]<positions[b] and positions[b]<i) implies
    (forall a in iota(n). forall b in iota(n). a<b and b<i implies not less(perm[b],perm[a])) implies
    (forall a in iota(n). a<j implies not less(perm[i],perm[a])) implies
    (forall b in iota(n). j<=b and b<i implies not less(perm[b],perm[i])) implies
    (forall a in iota(n). forall b in iota(n).
        a<b and b<=i implies not less(perm[positions[b]],perm[positions[a]]))
proof
    assume j<=i and i<n
    assume forall a in iota(n). perm[a]<n
    assume forall a in iota(n). positions[a]<n
    have forall a in iota(n). perm[positions[a]]<n by arithmetic
    assume positions[j]==i
    assume forall a in iota(n). a<j implies positions[a]<j
    assume forall b in iota(n). j<b and b<=i implies j<=positions[b] and positions[b]<i
    assume forall a in iota(n). forall b in iota(n). a<b and b<=i and a!=j and b!=j implies
        positions[a]<positions[b] and positions[b]<i
    assume forall a in iota(n). forall b in iota(n). a<b and b<i implies not less(perm[b],perm[a])
    assume forall a in iota(n). a<j implies not less(perm[i],perm[a])
    assume forall b in iota(n). j<=b and b<i implies not less(perm[b],perm[i])
    have forall a in iota(n). a==j implies positions[a]==i by arithmetic
    have forall a in iota(n). forall b in iota(n).
        a<b and b<=i and a!=j and b!=j implies not less(perm[positions[b]],perm[positions[a]]) by arithmetic
    have forall a in iota(n). forall b in iota(n).
        a<b and b==j implies less(perm[positions[b]],perm[positions[a]])==less(perm[i],perm[positions[a]]) by arithmetic
    have forall a in iota(n). forall b in iota(n).
        a<b and b==j implies not less(perm[positions[b]],perm[positions[a]]) by arithmetic
    have forall a in iota(n). forall b in iota(n).
        a==j and a<b and b<=i implies less(perm[positions[b]],perm[positions[a]])==less(perm[positions[b]],perm[i]) by arithmetic
    have forall a in iota(n). forall b in iota(n).
        a==j and a<b and b<=i implies not less(perm[positions[b]],perm[positions[a]]) by arithmetic
    show forall a in iota(n). forall b in iota(n).
        a<b and b<=i implies not less(perm[positions[b]],perm[positions[a]]) by arithmetic
end

theorem gatherRange[n:Nat,m:Nat](p:Array[Nat,n],indices:Array[Nat,m]):
    (forall a in iota(m). indices[a]<n) implies
    (forall b in iota(n). p[b]<n) implies
    (forall a in iota(m). p[indices[a]]<n)
proof
    assume forall a in iota(m). indices[a]<n
    assume forall b in iota(n). p[b]<n
    show forall a in iota(m). p[indices[a]]<n by arithmetic
end

theorem gatherInjective[n:Nat,m:Nat](p:Array[Nat,n],indices:Array[Nat,m]):
    (forall a in iota(m). indices[a]<n) implies
    (forall a in iota(m). forall b in iota(m). a!=b implies indices[a]!=indices[b]) implies
    (forall a in iota(n). forall b in iota(n). a!=b implies p[a]!=p[b]) implies
    (forall a in iota(m). forall b in iota(m). a!=b implies p[indices[a]]!=p[indices[b]])
proof
    assume forall a in iota(m). indices[a]<n
    assume forall a in iota(m). forall b in iota(m). a!=b implies indices[a]!=indices[b]
    assume forall a in iota(n). forall b in iota(n). a!=b implies p[a]!=p[b]
    show forall a in iota(m). forall b in iota(m). a!=b implies p[indices[a]]!=p[indices[b]] by arithmetic
end

// Move the item at i to j and shift [j,i) one position to the right.
fun insertionPositions[A,n:Nat](xs:Array[A,n],i:Nat,j:Nat) => (r:Array[Nat,n]) effects {}
    requires j<=i and i<n
    ensures forall k in iota(n). r[k]<n
    ensures forall a in iota(n). forall b in iota(n). a!=b implies r[a]!=r[b]
    ensures r[j]==i
    ensures forall a in iota(n). a<j implies r[a]<j
    ensures forall b in iota(n). j<b and b<=i implies j<=r[b] and r[b]<i
    ensures forall a in iota(n). forall b in iota(n). a<b and b<=i and a!=j and b!=j implies
        r[a]<r[b] and r[b]<i
do
    return tabulate([n],fun(k:Nat)=>
        if k<j or i<k then k else
            if k==j then i else k-1 end
        end)
end

theorem reindex[m:Nat](count:Nat,indices:Array[Nat,m],predicate:fn(Nat)->Bool effects {}):
    (forall j in iota(m). indices[j]<count) implies
    (forall i in iota(count). predicate(i)) implies
    (forall j in iota(m). predicate(indices[j]))
proof
    assume forall j in iota(m). indices[j]<count
    assume forall i in iota(count). predicate(i)
    show forall j in iota(m). predicate(indices[j]) by arithmetic
end

theorem indexedTransitivity[n:Nat](indices:Array[Nat,n],less:fn(Nat,Nat)->Bool effects {}):
    (forall a in iota(n). indices[a]<n) implies
    (forall a in iota(n). forall b in iota(n). forall c in iota(n).
        (not less(b,a) and not less(c,b)) implies not less(c,a)) implies
    (forall c in iota(n). forall a in iota(n). forall b in iota(n).
        (not less(indices[b],indices[a]) and not less(indices[c],indices[b]))
            implies not less(indices[c],indices[a]))
proof
    assume forall a in iota(n). indices[a]<n
    assume forall a in iota(n). forall b in iota(n). forall c in iota(n).
        (not less(b,a) and not less(c,b)) implies not less(c,a)
    have forall a in iota(n). forall b in iota(n). forall c in iota(n).
        (not less(b,indices[a]) and not less(c,b))
            implies not less(c,indices[a]) by arithmetic
    have forall a in iota(n). forall b in iota(n). forall c in iota(n).
        (not less(indices[b],indices[a]) and not less(c,indices[b]))
            implies not less(c,indices[a]) by arithmetic
    have forall c in iota(n). forall a in iota(n). forall b in iota(n).
        (not less(indices[b],indices[a]) and not less(c,indices[b]))
            implies not less(c,indices[a]) by arithmetic
    show forall c in iota(n). forall a in iota(n). forall b in iota(n).
        (not less(indices[b],indices[a]) and not less(indices[c],indices[b]))
            implies not less(indices[c],indices[a])
        by reindex(n,indices,fun(c:Nat)=>forall a in iota(n). forall b in iota(n).
            (not less(indices[b],indices[a]) and not less(c,indices[b]))
                implies not less(c,indices[a]))
end

theorem indexedAsymmetry[n:Nat](indices:Array[Nat,n],less:fn(Nat,Nat)->Bool effects {}):
    (forall a in iota(n). indices[a]<n) implies
    (forall a in iota(n). forall b in iota(n). less(a,b) implies not less(b,a)) implies
    (forall a in iota(n). forall b in iota(n).
        less(indices[a],indices[b]) implies not less(indices[b],indices[a]))
proof
    assume forall a in iota(n). indices[a]<n
    assume forall a in iota(n). forall b in iota(n). less(a,b) implies not less(b,a)
    show forall a in iota(n). forall b in iota(n).
        less(indices[a],indices[b]) implies not less(indices[b],indices[a]) by arithmetic
end

// At the end of the search, the immediate predecessor bounds the full left prefix.
theorem insertLeft[n:Nat](xs:Array[Nat,n],i:Nat,j:Nat,less:fn(Nat,Nat)->Bool effects {}):
    (j<=i and i<n) implies
    (forall a in iota(n). forall b in iota(n). a<b and b<i implies not less(xs[b],xs[a])) implies
    (j>0 implies not less(xs[i],xs[j-1])) implies
    (forall c in iota(n). forall a in iota(n). forall b in iota(n).
        (not less(xs[b],xs[a]) and not less(xs[c],xs[b])) implies not less(xs[c],xs[a])) implies
    (forall a in iota(n). a<j implies not less(xs[i],xs[a]))
proof
    assume j<=i and i<n
    assume forall a in iota(n). forall b in iota(n). a<b and b<i implies not less(xs[b],xs[a])
    assume j>0 implies not less(xs[i],xs[j-1])
    assume forall c in iota(n). forall a in iota(n). forall b in iota(n).
        (not less(xs[b],xs[a]) and not less(xs[c],xs[b])) implies not less(xs[c],xs[a])
    case j==0 do
        show forall a in iota(n). a<j implies not less(xs[i],xs[a]) by arithmetic
    else
        have j-1<i by arithmetic
        have not less(xs[i],xs[j-1]) by arithmetic
        have forall a in iota(n). a<j-1 implies not less(xs[j-1],xs[a]) by arithmetic
        have forall a in iota(n). a<j-1 implies not less(xs[i],xs[a]) by arithmetic
        have forall a in iota(n). a==j-1 implies less(xs[i],xs[a])==less(xs[i],xs[j-1]) by arithmetic
        show forall a in iota(n). a<j implies not less(xs[i],xs[a]) by arithmetic
    end
end

theorem insertRight[n:Nat](xs:Array[Nat,n],i:Nat,j:Nat,less:fn(Nat,Nat)->Bool effects {}):
    (j<i and i<n) implies
    not less(xs[j],xs[i]) implies
    (forall b in iota(n). j<b and b<i implies not less(xs[b],xs[i])) implies
    (forall b in iota(n). j<=b and b<i implies not less(xs[b],xs[i]))
proof
    assume j<i and i<n
    assume not less(xs[j],xs[i])
    assume forall b in iota(n). j<b and b<i implies not less(xs[b],xs[i])
    have forall b in iota(n). b==j implies less(xs[b],xs[i])==less(xs[j],xs[i]) by arithmetic
    show forall b in iota(n). j<=b and b<i implies not less(xs[b],xs[i]) by arithmetic
end

fun insertionPoint[n:Nat](xs:Array[Nat,n],i:Nat,less:fn(Nat,Nat)->Bool effects {}) => (r:Nat) effects {}
    requires i<n
    requires forall a in iota(n). forall b in iota(n). less(xs[a],xs[b]) implies not less(xs[b],xs[a])
    requires forall c in iota(n). forall a in iota(n). forall b in iota(n).
        (not less(xs[b],xs[a]) and not less(xs[c],xs[b])) implies not less(xs[c],xs[a])
    requires forall a in iota(n). forall b in iota(n). a<b and b<i implies not less(xs[b],xs[a])
    ensures r<=i
    ensures forall a in iota(n). a<r implies not less(xs[i],xs[a])
    ensures forall b in iota(n). r<=b and b<i implies not less(xs[b],xs[i])
do
    var j:Nat=i
    while j>0 and less(xs[i],xs[j-1])
        invariant j<=i
        invariant forall b in iota(n). j<=b and b<i implies not less(xs[b],xs[i])
        decreases j
    do
        let next=j-1
        have not less(xs[next],xs[i]) by arithmetic
        have forall b in iota(n). next<b and b<i implies not less(xs[b],xs[i]) by arithmetic
        have forall b in iota(n). next<=b and b<i implies not less(xs[b],xs[i])
            by insertRight(xs,i,next,less)
        j:=next
    end
    have j>0 implies not less(xs[i],xs[j-1]) by arithmetic
    have forall a in iota(n). a<j implies not less(xs[i],xs[a])
        by insertLeft(xs,i,j,less)
    return j
end

fun composeIndices[n:Nat](perm:Array[Nat,n],positions:Array[Nat,n]) => (r:Array[Nat,n]) effects {}
    requires forall a in iota(n). perm[a]<n
    requires forall a in iota(n). positions[a]<n
    requires forall a in iota(n). forall b in iota(n). a!=b implies perm[a]!=perm[b]
    requires forall a in iota(n). forall b in iota(n). a!=b implies positions[a]!=positions[b]
    ensures forall a in iota(n). r[a]<n
    ensures forall a in iota(n). forall b in iota(n). a!=b implies r[a]!=r[b]
    ensures r==perm[positions]
do
    have forall a in iota(n). perm[positions[a]]<n by gatherRange(perm,positions)
    have forall a in iota(n). forall b in iota(n). a!=b implies perm[positions[a]]!=perm[positions[b]]
        by gatherInjective(perm,positions)
    return perm[positions]
end

fun place[n:Nat](perm:Array[Nat,n],positions:Array[Nat,n],i:Nat,j:Nat,less:fn(Nat,Nat)->Bool effects {}) => (r:Array[Nat,n]) effects {}
    requires j<=i and i<n
    requires forall index in iota(n). perm[index]<n
    requires forall a in iota(n). forall b in iota(n). a!=b implies perm[a]!=perm[b]
    requires forall a in iota(n). forall b in iota(n).
        a<b and b<i implies not less(perm[b],perm[a])
    requires forall a in iota(n). a<j implies not less(perm[i],perm[a])
    requires forall b in iota(n). j<=b and b<i implies not less(perm[b],perm[i])
    requires forall a in iota(n). positions[a]<n
    requires positions[j]==i
    requires forall a in iota(n). a<j implies positions[a]<j
    requires forall b in iota(n). j<b and b<=i implies j<=positions[b] and positions[b]<i
    requires forall a in iota(n). forall b in iota(n). a<b and b<=i and a!=j and b!=j implies
        positions[a]<positions[b] and positions[b]<i
    requires forall a in iota(n). forall b in iota(n). a!=b implies positions[a]!=positions[b]
    ensures forall index in iota(n). r[index]<n
    ensures forall a in iota(n). forall b in iota(n). a!=b implies r[a]!=r[b]
    ensures forall a in iota(n). forall b in iota(n).
        a<b and b<=i implies not less(r[b],r[a])
do
    have forall a in iota(n). forall b in iota(n).
        a<b and b<=i implies not less(perm[positions[b]],perm[positions[a]])
        by insertionOrder(perm,positions,i,j,less)
    return composeIndices(perm,positions)
end

// Each pass extends the ordered prefix by one original index.
fun gradeIndices[A,n:Nat](input:Array[A,n],less:fn(Nat,Nat)->Bool effects {}) => (r:Array[Nat,n]) effects {}
    requires forall a in iota(n). forall b in iota(n). less(a,b) implies not less(b,a)
    requires forall a in iota(n). forall b in iota(n). forall c in iota(n).
        (not less(b,a) and not less(c,b)) implies not less(c,a)
    ensures forall a in iota(n). r[a]<n
    ensures forall a in iota(n). forall b in iota(n). a!=b implies r[a]!=r[b]
    ensures forall a in iota(n). forall b in iota(n). a<b implies not less(r[b],r[a])
do
    var perm:Array[Nat,n]=iota(n)
    var i:Nat=1
    while i<n
        invariant i<=n+1
        invariant forall a in iota(n). perm[a]<n
        invariant forall a in iota(n). forall b in iota(n). a!=b implies perm[a]!=perm[b]
        invariant forall a in iota(n). forall b in iota(n). a<b and b<i implies not less(perm[b],perm[a])
        decreases n+1-i
    do
        have forall a in iota(n). forall b in iota(n).
            less(perm[a],perm[b]) implies not less(perm[b],perm[a]) by indexedAsymmetry(perm,less)
        have forall c in iota(n). forall a in iota(n). forall b in iota(n).
            (not less(perm[b],perm[a]) and not less(perm[c],perm[b])) implies not less(perm[c],perm[a])
                by indexedTransitivity(perm,less)
        let j=insertionPoint(perm,i,less)
        let positions=insertionPositions(perm,i,j)
        perm:=place(perm,positions,i,j,less)
        i:=i+1
    end
    return perm
end

fun grade[T:Ord,n:Nat](xs:Array[T,n]) => (r:Array[Nat,n]) effects {}
do
    let less:fn(Nat,Nat)->Bool effects {}=fun(a:Nat,b:Nat)=>
        if a<n and b<n then xs[a]<xs[b] else false end
    let order=gradeIndices(xs,less)
    have forall a in iota(n). forall b in iota(n).
        a<b implies not less(order[b],order[a]) by arithmetic
    have forall a in iota(n). forall b in iota(n).
        a<b implies not (xs[order[b]]<xs[order[a]]) by arithmetic
    return order
end

fun sort[T:Ord,n:Nat](xs:Array[T,n]) => (r:Array[T,n]) effects {}
do
    let order=grade(xs)
    have forall index in order. index<n by arithmetic
    let result=xs[order]
    have forall a in iota(n). forall b in iota(n).
        a<b implies not (result[b]<result[a]) by arithmetic
    return result
end
