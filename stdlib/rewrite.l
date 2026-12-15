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
