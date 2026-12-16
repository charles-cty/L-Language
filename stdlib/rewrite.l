// The proof of this rule uses only the vector constructors and scalar arithmetic.
rewrite theorem maskedSum[n:Nat](mask:Array[Bool,n],x:Array[Integer,n]):
    sum(compress(mask,x))==sum(select(mask,x,0))
proof
    induct (mask,x) by auto
end

rewrite theorem reverseTwice[n:Nat](x:Array[I64,n]): reverse(reverse(x))==x
proof show reverse(reverse(x))==x by auto end

rewrite theorem translateMin[n:Nat](xs:Array[Integer,n],b:Integer):
    n>0 implies minimum(b+xs)==b+minimum(xs)
proof
    assume n>0
    show minimum(b+xs)==b+minimum(xs) by auto
end

rewrite theorem translateMax[n:Nat](xs:Array[Integer,n],b:Integer):
    n>0 implies maximum(b+xs)==b+maximum(xs)
proof
    assume n>0
    show maximum(b+xs)==b+maximum(xs) by auto
end

rewrite theorem stepRange[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):
    all(p<n) implies i<n implies (ancestorAt(p,i,k)<n iff true)
proof
    assume all(p<n)
    assume i<n
    induct k do
        case zero do
            show ancestorAt(p,i,k)<n iff true by auto
        end
        case successor do
            have (ancestorAt(p,i,k-1)<n iff true) by induction
            have ancestorAt(p,i,k-1)<n by auto
            have p[ancestorAt(p,i,k-1)]<n by auto
            show ancestorAt(p,i,k)<n iff true by auto
        end
    end
end

rewrite theorem composeSteps[n:Nat](p:Array[Nat,n],i:Nat,a:Nat,b:Nat):
    all(p<n) implies i<n implies ancestorAt(p,ancestorAt(p,i,a),b)==ancestorAt(p,i,a+b)
proof
    assume all(p<n)
    assume i<n
    have (ancestorAt(p,i,a)<n iff true) by stepRange(p,i,a)
    induct b by auto
end

rewrite theorem renameSteps[n:Nat,m:Nat](p:Array[Nat,n],q:Array[Nat,m],f:Array[Nat,n],i:Nat,k:Nat):
    all(p<n) implies all(q<m) implies all(f<m) implies
    (forall j in iota(n). q[f[j]]==f[p[j]]) implies i<n implies
    ((f[ancestorAt(p,i,k)]==ancestorAt(q,f[i],k)) iff true)
proof
    assume all(p<n)
    assume all(q<m)
    assume all(f<m)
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

rewrite theorem strictlyBelow[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):
    all(p<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies
    i<n implies p[i]!=i implies k>0 implies (d[ancestorAt(p,i,k)]<d[i] iff true)
proof
    assume all(p<n)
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
                    show (d[ancestorAt(p,i,k)]<d[i] iff true) by auto
                else
                    show (d[ancestorAt(p,i,k)]<d[i] iff true) by auto
                end
            end
        end
    end
end

rewrite theorem translateMinRight[n:Nat](xs:Array[Integer,n],b:Integer):
    n>0 implies minimum(xs+b)==minimum(xs)+b
proof
    assume n>0
    show minimum(xs+b)==minimum(xs)+b by auto
end

rewrite theorem translateMaxRight[n:Nat](xs:Array[Integer,n],b:Integer):
    n>0 implies maximum(xs+b)==maximum(xs)+b
proof
    assume n>0
    show maximum(xs+b)==maximum(xs)+b by auto
end

rewrite theorem selectionLength[A,n:Nat](mask:Array[Bool,n],xs:Array[A,n]):
    (size(compress(mask,xs))<=n iff true)
proof
    induct (mask,xs) by auto
end

rewrite theorem repeatTake[n:Nat](xs:Array[Nat,n],k:Nat):
    k<=n implies take(k,take(k,xs))==take(k,xs)
proof
    assume k<=n
    show take(k,take(k,xs))==take(k,xs) by auto
end

theorem equalSums[n:Nat](a:Array[Nat,n],b:Array[Nat,n]):
    a==b implies sum(a)==sum(b)
proof
    assume a==b
    show sum(a)==sum(b) by auto
end

rewrite theorem sumStep(n:Nat):
    sum(iota(n+1))==sum(iota(n))+n
proof
    have iota(n+1)==concat(iota(n),[n]) by auto
    have sum(iota(n+1))==sum(concat(iota(n),[n])) by equalSums(iota(n+1),concat(iota(n),[n]))
    show sum(iota(n+1))==sum(iota(n))+n by auto
end

rewrite theorem extendIota(n:Nat):
    concat(iota(n),[n])==iota(n+1)
proof show concat(iota(n),[n])==iota(n+1) by auto end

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
    all(p<n) implies i<n implies
    exists a in iota(n+1). exists b in iota(n+1).
        a<b and orbitAt(p,i,a)==orbitAt(p,i,b)
proof
    assume all(p<n)
    assume i<n
    have (orbitAt(p,i,0)<n iff true) by stepRange(p,i,0)
    have forall j in iota(n+1). orbitAt(p,i,j)<n by auto
    show exists a in iota(n+1). exists b in iota(n+1).
        a<b and orbitAt(p,i,a)==orbitAt(p,i,b)
        by pigeonhole(tabulate([n+1],fun(j:Nat)=>orbitAt(p,i,j)),n)
end

theorem constantOrbit[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):
    all(p<n) implies i<n implies p[i]==i implies orbitAt(p,i,k)==i
proof
    assume all(p<n)
    assume i<n
    assume p[i]==i
    induct by auto
end

theorem fromFixed[n:Nat](p:Array[Nat,n],i:Nat,a:Nat,k:Nat):
    all(p<n) implies i<n implies a<=k implies
    p[orbitAt(p,i,a)]==orbitAt(p,i,a) implies orbitAt(p,i,k)==orbitAt(p,i,a)
proof
    assume all(p<n)
    assume i<n
    assume a<=k
    assume p[orbitAt(p,i,a)]==orbitAt(p,i,a)
    have orbitAt(p,i,a)<n by stepRange(p,i,a)
    have orbitAt(p,orbitAt(p,i,a),k-a)==orbitAt(p,i,a+(k-a)) by composeSteps(p,i,a,k-a)
    have orbitAt(p,orbitAt(p,i,a),k-a)==orbitAt(p,i,a) by constantOrbit(p,orbitAt(p,i,a),k-a)
    have a+(k-a)==k by auto
    show orbitAt(p,i,k)==orbitAt(p,i,a) by auto
end

theorem collisionFixed[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat,a:Nat,b:Nat):
    all(p<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies
    i<n implies k+1>=n implies a<b implies b<n+1 implies
    orbitAt(p,i,a)==orbitAt(p,i,b) implies p[orbitAt(p,i,k)]==orbitAt(p,i,k)
proof
    assume all(p<n)
    assume forall j in iota(n). p[j]==j or d[p[j]]<d[j]
    assume i<n
    assume k+1>=n
    assume a<b
    assume b<n+1
    assume orbitAt(p,i,a)==orbitAt(p,i,b)
    have orbitAt(p,i,a)<n by stepRange(p,i,a)
    case p[orbitAt(p,i,a)]==orbitAt(p,i,a) do
        have orbitAt(p,i,k)==orbitAt(p,i,a) by fromFixed(p,i,a,k)
        show p[orbitAt(p,i,k)]==orbitAt(p,i,k) by auto
    else
        have orbitAt(p,orbitAt(p,i,a),b-a)==orbitAt(p,i,a+(b-a)) by composeSteps(p,i,a,b-a)
        have a+(b-a)==b by auto
        have orbitAt(p,orbitAt(p,i,a),b-a)==orbitAt(p,i,a) by auto
        have d[orbitAt(p,orbitAt(p,i,a),b-a)]<d[orbitAt(p,i,a)] by strictlyBelow(p,d,orbitAt(p,i,a),b-a)
        have false by auto
        show p[orbitAt(p,i,k)]==orbitAt(p,i,k) by auto
    end
end

rewrite theorem stablePowers[n:Nat](p:Array[Nat,n],d:Array[Nat,n],i:Nat,k:Nat):
    all(p<n) implies (forall j in iota(n). p[j]==j or d[p[j]]<d[j]) implies
    i<n implies k+1>=n implies p[orbitAt(p,i,k)]==orbitAt(p,i,k)
proof
    assume all(p<n)
    assume forall j in iota(n). p[j]==j or d[p[j]]<d[j]
    assume i<n
    assume k+1>=n
    have exists a in iota(n+1). exists b in iota(n+1).
        a<b and orbitAt(p,i,a)==orbitAt(p,i,b) by repetition(p,i)
    show p[orbitAt(p,i,k)]==orbitAt(p,i,k) by collisionFixed
end

theorem advanceWitness[n:Nat](p:Array[Nat,n],i:Nat,k:Nat,j:Nat,a:Nat,b:Nat):
    all(p<n) implies i<n implies j<n implies a<b implies b<n+1 implies
    orbitAt(p,i,a)==orbitAt(p,i,b) implies orbitAt(p,i,j)==orbitAt(p,i,k) implies
    exists t in iota(n). orbitAt(p,i,t)==orbitAt(p,i,k+1)
proof
    assume all(p<n)
    assume i<n
    assume j<n
    assume a<b
    assume b<n+1
    assume orbitAt(p,i,a)==orbitAt(p,i,b)
    assume orbitAt(p,i,j)==orbitAt(p,i,k)
    have orbitAt(p,i,j+1)==orbitAt(p,i,k+1) by auto
    case j+1<n do
        witness j+1
        show orbitAt(p,i,j+1)==orbitAt(p,i,k+1) by auto
    else
        have b<=j+1 by auto
        have orbitAt(p,orbitAt(p,i,a),j+1-b)==orbitAt(p,i,a+(j+1-b)) by composeSteps(p,i,a,j+1-b)
        have orbitAt(p,orbitAt(p,i,b),j+1-b)==orbitAt(p,i,b+(j+1-b)) by composeSteps(p,i,b,j+1-b)
        have orbitAt(p,orbitAt(p,i,a),j+1-b)==orbitAt(p,orbitAt(p,i,b),j+1-b) by auto
        have b+(j+1-b)==j+1 by auto
        have orbitAt(p,i,b+(j+1-b))==orbitAt(p,i,j+1) by auto
        witness a+(j+1-b)
        show orbitAt(p,i,a+(j+1-b))==orbitAt(p,i,k+1) by auto
    end
end

theorem boundedPower[n:Nat](p:Array[Nat,n],i:Nat,k:Nat):
    all(p<n) implies i<n implies exists j in iota(n). orbitAt(p,i,j)==orbitAt(p,i,k)
proof
    assume all(p<n)
    assume i<n
    have exists a in iota(n+1). exists b in iota(n+1).
        a<b and orbitAt(p,i,a)==orbitAt(p,i,b) by repetition(p,i)
    induct k do
        case zero do
            witness 0
            show orbitAt(p,i,0)==orbitAt(p,i,k) by auto
        end
        case successor do
            have exists j in iota(n). orbitAt(p,i,j)==orbitAt(p,i,k-1) by induction
            show exists j in iota(n). orbitAt(p,i,j)==orbitAt(p,i,k) by advanceWitness
        end
    end
end

rewrite theorem visitsPower[n:Nat](p:Array[Nat,n],i:Nat,k:Nat,limit:Nat):
    all(p<n) implies i<n implies n<=limit+1 implies
    (visitsWithin(p,i,orbitAt(p,i,k),limit) iff true)
proof
    assume all(p<n)
    assume i<n
    assume n<=limit+1
    have exists j in iota(n). orbitAt(p,i,j)==orbitAt(p,i,k) by boundedPower(p,i,k)
    show visitsWithin(p,i,orbitAt(p,i,k),limit) iff true by auto
end
