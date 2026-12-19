module ParentVectors

fun follow[n:Nat](p:Array[Nat,n],i:Nat) => (r:Nat) effects {} do
    return if i<n then p[i] else i end
end

fun walk[n:Nat,k:Nat](p:Array[Nat,n],i:Nat,ticks:Array[Nat,k]) => (r:Nat) effects {} do
    return foldl(fun(index:Nat,tick:Nat)=>follow(p,index),i,ticks)
end

theorem walkRange[n:Nat,k:Nat](p:Array[Nat,n],i:Nat,ticks:Array[Nat,k]):
    (forall item in p. item<n) implies i<n implies walk(p,i,ticks)<n
proof
    assume forall item in p. item<n
    assume i<n
    induct ticks do
        case empty do
            show walk(p,i,ticks)<n by arithmetic
        end
        case append do
            have walk(p,i,take(k-1,ticks))<n by induction
            have p[walk(p,i,take(k-1,ticks))]<n by arithmetic
            show walk(p,i,ticks)<n by arithmetic
        end
    end
end

signature fun ancestorAt[n:Nat](p:Array[Nat,n],i:Nat,k:Nat) => (r:Nat)
    effects {}
    requires forall item in p. item<n
    requires i<n
    ensures r<n
end

fun ancestorAt[n:Nat](p:Array[Nat,n],i:Nat,k:Nat) => (r:Nat) effects {} do
    have walk(p,i,iota(k))<n by walkRange(p,i,iota(k))
    return walk(p,i,iota(k))
end

signature fun ancestor[n:Nat](p:Array[Nat,n],i:Nat,j:Nat) => (r:Bool)
    effects {}
    requires forall item in p. item<n
    requires i<n
    requires j<n
end

fun ancestor[n:Nat](p:Array[Nat,n],i:Nat,j:Nat) => (r:Bool) effects {} do
    return exists k in iota(n). ancestorAt(p,i,k)==j
end

rewrite theorem expandIota(k:Nat):iota(k+1)==concat(iota(k),[k])
proof
    show iota(k+1)==concat(iota(k),[k]) by arithmetic
end

export rewrite theorem origin[n:Nat](p:Array[Nat,n],i:Nat):
    (forall item in p. item<n) implies i<n implies ancestorAt(p,i,0)==i
proof
    assume forall item in p. item<n
    assume i<n
    show ancestorAt(p,i,0)==i by arithmetic
end

export rewrite theorem nextStep[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):
    (forall item in p. item<n) implies i<n implies ancestorAt(p,i,k+1)==p[ancestorAt(p,i,k)]
proof
    assume forall item in p. item<n
    assume i<n
    have ancestorAt(p,i,k)<n by arithmetic
    have iota(k+1)==concat(iota(k),[k]) by expandIota(k)
    have walk(p,i,concat(iota(k),[k]))==follow(p,walk(p,i,iota(k))) by arithmetic
    show ancestorAt(p,i,k+1)==p[ancestorAt(p,i,k)] by arithmetic
end

export rewrite theorem oneStep[n:Nat](p:Array[Nat,n],i:Nat):
    (forall item in p. item<n) implies i<n implies ancestorAt(p,i,1)==p[i]
proof
    assume forall item in p. item<n
    assume i<n
    have ancestorAt(p,i,0)==i by origin(p,i)
    have ancestorAt(p,i,1)==p[ancestorAt(p,i,0)] by nextStep(p,i,0)
    show ancestorAt(p,i,1)==p[i] by arithmetic
end

export rewrite theorem stepRange[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):
    (forall item in p. item<n) implies i<n implies (ancestorAt(p,i,k)<n iff true)
proof
    assume (forall item in p. item<n)
    assume i<n
    show ancestorAt(p,i,k)<n iff true by arithmetic
end

export rewrite theorem composeSteps[n:Nat](p:Array[Nat,n],i:Nat,a:Nat,b:Nat):
    (forall item in p. item<n) implies i<n implies ancestorAt(p,ancestorAt(p,i,a),b)==ancestorAt(p,i,a+b)
proof
    assume (forall item in p. item<n)
    assume i<n
    have (ancestorAt(p,i,a)<n iff true) by stepRange(p,i,a)
    induct b by auto
end

export rewrite theorem renameSteps[n:Nat,m:Nat](p:Array[Nat,n],q:Array[Nat,m],f:Array[Nat,n],i:Nat,k:Nat):
    (forall item in p. item<n) implies (forall item in q. item<m) implies (forall item in f. item<m) implies
    (forall j in iota(n). q[f[j]]==f[p[j]]) implies i<n implies
    ((f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k)) iff true)
proof
    assume (forall item in p. item<n)
    assume (forall item in q. item<m)
    assume (forall item in f. item<m)
    assume forall j in iota(n). q[f[j]]==f[p[j]]
    assume i<n
    induct k do
        case zero do
            show (f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k)) iff true by auto
        end
        case successor do
            have (f[ancestorAt(p,i,k-1)]==ancestorAt(q,f[i],k-1)) iff true by induction
            have f[ancestorAt(p,i,k-1)]==ancestorAt(q,f[i],k-1) by auto
            have (ancestorAt(p,i,k-1)<n iff true) by stepRange(p,i,k-1)
            have ancestorAt(p,i,k-1)<n by auto
            have q[f[ancestorAt(p,i,k-1)]]==f[p[ancestorAt(p,i,k-1)]] by auto
            have f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k) by auto
            show (f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k)) iff true by auto
        end
    end
end

export rewrite theorem strictlyBelow[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):
    (forall item in p. item<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies
    i<n implies p[i]!=i implies k>0 implies (d[ancestorAt(p,i,k)]<d[i] iff true)
proof
    assume (forall item in p. item<n)
    assume forall j in iota(n). p[j]==j or d[p[j]]<d[j]
    assume i<n
    assume p[i]!=i
    assume k>0
    induct k do
        case zero do
        end
        case successor do
            have (ancestorAt(p,i,k-1)<n iff true) by stepRange(p,i,k-1)
            have ancestorAt(p,i,k-1)<n by auto
            have ancestorAt(p,i,k)==p[ancestorAt(p,i,k-1)] by arithmetic
            have p[ancestorAt(p,i,k-1)]==ancestorAt(p,i,k-1) or
                 d[p[ancestorAt(p,i,k-1)]]<d[ancestorAt(p,i,k-1)] by auto
            case k==1 do
                have k-1==0 by auto
                have ancestorAt(p,i,k-1)==i by auto
                have d[p[i]]<d[i] by auto
                show (d[ancestorAt(p,i,k)]<d[i] iff true) by auto
            else
                have (d[ancestorAt(p,i,k-1)]<d[i] iff true) by induction
                case p[ancestorAt(p,i,k-1)]==ancestorAt(p,i,k-1) do
                    have d[p[ancestorAt(p,i,k-1)]]==d[ancestorAt(p,i,k-1)] by arithmetic
                    show (d[ancestorAt(p,i,k)]<d[i] iff true) by auto
                else
                    have d[p[ancestorAt(p,i,k-1)]]<d[ancestorAt(p,i,k-1)] by arithmetic
                    show (d[ancestorAt(p,i,k)]<d[i] iff true) by auto
                end
            end
        end
    end
end

// The table can change at each predecessor. Delete the first image and
// renumber larger images to obtain an injection into one fewer positions.
theorem noInjection(xs:Bytes,n:Nat):
    size(xs)==n+1 implies
    (forall a in iota(n+1). xs[a]<n) implies
    (forall a in iota(n+1). forall b in iota(n+1). a<b implies xs[a]!=xs[b]) implies false
proof
    assume size(xs)==n+1
    assume forall a in iota(n+1). xs[a]<n
    assume forall a in iota(n+1). forall b in iota(n+1). a<b implies xs[a]!=xs[b]
    induct n generalizing xs do
        case zero do
            have xs[0]<n by auto
            show false by auto
        end
        case successor do
            have xs[0]<n by auto
            have forall j in iota(n). xs[j+1]!=xs[0] by auto
            have forall j in iota(n). (if xs[j+1]<xs[0] then xs[j+1] else xs[j+1]-1 end)<n-1 by auto
            have forall a in iota(n). forall b in iota(n). a<b implies
                (if xs[a+1]<xs[0] then xs[a+1] else xs[a+1]-1 end)!=
                (if xs[b+1]<xs[0] then xs[b+1] else xs[b+1]-1 end) by auto
            show false by induction(tabulate([n],fun(j:Nat)=>
                if xs[j+1]<xs[0] then xs[j+1] else xs[j+1]-1 end))
        end
    end
end

theorem pigeonhole(xs:Bytes,n:Nat):
    size(xs)==n+1 implies (forall j in iota(n+1). xs[j]<n) implies
    exists a in iota(n+1). exists b in iota(n+1). a<b and xs[a]==xs[b]
proof
    assume size(xs)==n+1
    assume forall j in iota(n+1). xs[j]<n
    case exists a in iota(n+1). exists b in iota(n+1). a<b and xs[a]==xs[b] do
        show exists a in iota(n+1). exists b in iota(n+1). a<b and xs[a]==xs[b] by auto
    else
        have forall a in iota(n+1). forall b in iota(n+1). a<b implies xs[a]!=xs[b] by auto
        have false by noInjection(xs,n)
        show exists a in iota(n+1). exists b in iota(n+1). a<b and xs[a]==xs[b] by auto
    end
end

theorem repetition[n:Nat](p:Array[Nat,n],i:Nat):
    (forall item in p. item<n) implies i<n implies
    exists a in iota(n+1). exists b in iota(n+1).
        a<b and ancestorAt(p,i,a)==ancestorAt(p,i,b)
proof
    assume (forall item in p. item<n)
    assume i<n
    have (ancestorAt(p,i,0)<n iff true) by stepRange(p,i,0)
    have forall j in iota(n+1). ancestorAt(p,i,j)<n by auto
    show exists a in iota(n+1). exists b in iota(n+1).
        a<b and ancestorAt(p,i,a)==ancestorAt(p,i,b)
        by pigeonhole(tabulate([n+1],fun(j:Nat)=>ancestorAt(p,i,j)),n)
end

theorem constantOrbit[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):
    (forall item in p. item<n) implies i<n implies p[i]==i implies ancestorAt(p,i,k)==i
proof
    assume (forall item in p. item<n)
    assume i<n
    assume p[i]==i
    induct by auto
end

theorem fromFixed[n:Nat](p:Array[Nat,n],i:Nat,a:Nat,k:Nat):
    (forall item in p. item<n) implies i<n implies a<=k implies
    p[ancestorAt(p,i,a)]==ancestorAt(p,i,a) implies ancestorAt(p,i,k)==ancestorAt(p,i,a)
proof
    assume (forall item in p. item<n)
    assume i<n
    assume a<=k
    assume p[ancestorAt(p,i,a)]==ancestorAt(p,i,a)
    have ancestorAt(p,i,a)<n by stepRange(p,i,a)
    have ancestorAt(p,ancestorAt(p,i,a),k-a)==ancestorAt(p,i,a+(k-a)) by composeSteps(p,i,a,k-a)
    have ancestorAt(p,ancestorAt(p,i,a),k-a)==ancestorAt(p,i,a) by constantOrbit(p,ancestorAt(p,i,a),k-a)
    have a+(k-a)==k by auto
    show ancestorAt(p,i,k)==ancestorAt(p,i,a) by auto
end

theorem collisionFixed[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat,a:Nat,b:Nat):
    (forall item in p. item<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies
    i<n implies k+1>=n implies a<b implies b<n+1 implies
    ancestorAt(p,i,a)==ancestorAt(p,i,b) implies p[ancestorAt(p,i,k)]==ancestorAt(p,i,k)
proof
    assume (forall item in p. item<n)
    assume forall j in iota(n). p[j]==j or d[p[j]]<d[j]
    assume i<n
    assume k+1>=n
    assume a<b
    assume b<n+1
    assume ancestorAt(p,i,a)==ancestorAt(p,i,b)
    have ancestorAt(p,i,a)<n by stepRange(p,i,a)
    case p[ancestorAt(p,i,a)]==ancestorAt(p,i,a) do
        have ancestorAt(p,i,k)==ancestorAt(p,i,a) by fromFixed(p,i,a,k)
        show p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) by auto
    else
        have ancestorAt(p,ancestorAt(p,i,a),b-a)==ancestorAt(p,i,a+(b-a)) by composeSteps(p,i,a,b-a)
        have a+(b-a)==b by auto
        have ancestorAt(p,ancestorAt(p,i,a),b-a)==ancestorAt(p,i,a) by auto
        have d[ancestorAt(p,ancestorAt(p,i,a),b-a)]<d[ancestorAt(p,i,a)] by strictlyBelow(p,d,ancestorAt(p,i,a),b-a)
        have false by auto
        show p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) by auto
    end
end

export rewrite theorem stablePowers[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):
    (forall item in p. item<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies
    i<n implies k+1>=n implies p[ancestorAt(p,i,k)]==ancestorAt(p,i,k)
proof
    assume (forall item in p. item<n)
    assume forall j in iota(n). p[j]==j or d[p[j]]<d[j]
    assume i<n
    assume k+1>=n
    have exists a in iota(n+1). exists b in iota(n+1).
        a<b and ancestorAt(p,i,a)==ancestorAt(p,i,b) by repetition(p,i)
    show p[ancestorAt(p,i,k)]==ancestorAt(p,i,k) by collisionFixed
end

theorem advanceWitness[n:Nat](p:Array[Nat,n],i:Nat,k:Nat,j:Nat,a:Nat,b:Nat):
    (forall item in p. item<n) implies i<n implies j<n implies a<b implies b<n+1 implies
    ancestorAt(p,i,a)==ancestorAt(p,i,b) implies ancestorAt(p,i,j)==ancestorAt(p,i,k) implies
    exists t in iota(n). ancestorAt(p,i,t)==ancestorAt(p,i,k+1)
proof
    assume (forall item in p. item<n)
    assume i<n
    assume j<n
    assume a<b
    assume b<n+1
    assume ancestorAt(p,i,a)==ancestorAt(p,i,b)
    assume ancestorAt(p,i,j)==ancestorAt(p,i,k)
    have ancestorAt(p,i,j+1)==ancestorAt(p,i,k+1) by auto
    case j+1<n do
        witness j+1
        show ancestorAt(p,i,j+1)==ancestorAt(p,i,k+1) by auto
    else
        have b<=j+1 by auto
        have ancestorAt(p,ancestorAt(p,i,a),j+1-b)==ancestorAt(p,i,a+(j+1-b)) by composeSteps(p,i,a,j+1-b)
        have ancestorAt(p,ancestorAt(p,i,b),j+1-b)==ancestorAt(p,i,b+(j+1-b)) by composeSteps(p,i,b,j+1-b)
        have ancestorAt(p,ancestorAt(p,i,a),j+1-b)==ancestorAt(p,ancestorAt(p,i,b),j+1-b) by auto
        have b+(j+1-b)==j+1 by auto
        have ancestorAt(p,i,b+(j+1-b))==ancestorAt(p,i,j+1) by auto
        witness a+(j+1-b)
        show ancestorAt(p,i,a+(j+1-b))==ancestorAt(p,i,k+1) by auto
    end
end

theorem boundedPower[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):
    (forall item in p. item<n) implies i<n implies exists j in iota(n). ancestorAt(p,i,j)==ancestorAt(p,i,k)
proof
    assume (forall item in p. item<n)
    assume i<n
    have exists a in iota(n+1). exists b in iota(n+1).
        a<b and ancestorAt(p,i,a)==ancestorAt(p,i,b) by repetition(p,i)
    induct k do
        case zero do
            witness 0
            show ancestorAt(p,i,0)==ancestorAt(p,i,k) by auto
        end
        case successor do
            have exists j in iota(n). ancestorAt(p,i,j)==ancestorAt(p,i,k-1) by induction
            show exists j in iota(n). ancestorAt(p,i,j)==ancestorAt(p,i,k) by advanceWitness
        end
    end
end

export rewrite theorem visitsPower[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):
    (forall item in p. item<n) implies i<n implies
    (ancestor(p,i,ancestorAt(p,i,k)) iff true)
proof
    assume forall item in p. item<n
    assume i<n
    have exists j in iota(n). ancestorAt(p,i,j)==ancestorAt(p,i,k) by boundedPower(p,i,k)
    show ancestor(p,i,ancestorAt(p,i,k)) iff true by arithmetic
end

export theorem reflexive[n:Nat](p:Array[Nat,n],i:Nat):
    (forall item in p. item<n) implies i<n implies ancestor(p,i,i)
proof
    assume forall item in p. item<n
    assume i<n
    have exists k in iota(n). ancestorAt(p,i,k)==i proof
        witness 0
        show ancestorAt(p,i,0)==i by origin(p,i)
    end
    show ancestor(p,i,i) by arithmetic
end
