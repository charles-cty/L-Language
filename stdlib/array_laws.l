module ArrayLaws

// Use an ordinary total observer to name the Integer fold in equalities.
model fun integerSum[n:Nat](xs:Array[Integer,n]) => (r:Integer) effects {} do
    return foldr(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs)
end

theorem sumAppendReversed[n:Nat](xs:Array[Integer,n],y:Integer):
    integerSum(concat(reverse(xs),[y]))==integerSum(reverse(xs))+y
proof
    induct xs do
        case empty do
            show integerSum(concat(reverse(xs),[y]))==integerSum(reverse(xs))+y by arithmetic
        end
        case append do
            have integerSum(concat(reverse(take(n-1,xs)),[y]))==
                integerSum(reverse(take(n-1,xs)))+y by induction
            have reverse(xs)==concat([xs[n-1]],reverse(take(n-1,xs))) by arithmetic
            have concat(reverse(xs),[y])==
                concat([xs[n-1]],concat(reverse(take(n-1,xs)),[y])) by arithmetic
            have integerSum(reverse(xs))==xs[n-1]+integerSum(reverse(take(n-1,xs))) by arithmetic
            have integerSum(concat(reverse(xs),[y]))==
                xs[n-1]+integerSum(concat(reverse(take(n-1,xs)),[y])) by arithmetic
            show integerSum(concat(reverse(xs),[y]))==integerSum(reverse(xs))+y by arithmetic
        end
    end
end

theorem integerSumAppend[n:Nat](xs:Array[Integer,n],y:Integer):
    integerSum(concat(xs,[y]))==integerSum(xs)+y
proof
    have reverse(reverse(xs))==xs by arithmetic
    have integerSum(concat(reverse(reverse(xs)),[y]))==
        integerSum(reverse(reverse(xs)))+y by sumAppendReversed(reverse(xs),y)
    show integerSum(concat(xs,[y]))==integerSum(xs)+y by arithmetic
end

theorem integerSumDefinition[n:Nat](xs:Array[Integer,n]):sum(xs)==integerSum(xs)
proof
    show sum(xs)==integerSum(xs) by arithmetic
end

model fun positiveParts[n:Nat](xs:Array[Integer,n]) => (r:Array[Integer,n]) effects {} do
    return rank(max,(0,0))(0,xs)
end

model fun masked[n:Nat](mask:Array[Bool,n],xs:Array[Integer,n]) => (r:Array[Integer,n]) effects {} do
    return rank(select,(0,0,0))(mask,xs,0)
end

theorem maskedSumObserver[n:Nat](mask:Array[Bool,n],xs:Array[Integer,n]):
    integerSum(compress(mask,xs))==integerSum(masked(mask,xs))
proof
    induct (mask,xs) do
        case empty do
            show integerSum(compress(mask,xs))==integerSum(masked(mask,xs)) by arithmetic
        end
        case append do
            have integerSum(compress(take(n-1,mask),take(n-1,xs)))==
                integerSum(masked(take(n-1,mask),take(n-1,xs))) by induction
            have masked(mask,xs)==concat(masked(take(n-1,mask),take(n-1,xs)),
                [if mask[n-1] then xs[n-1] else toInteger(0) end]) by arithmetic
            have integerSum(concat(masked(take(n-1,mask),take(n-1,xs)),
                [if mask[n-1] then xs[n-1] else toInteger(0) end]))==
                integerSum(masked(take(n-1,mask),take(n-1,xs)))+
                (if mask[n-1] then xs[n-1] else toInteger(0) end)
                by integerSumAppend(masked(take(n-1,mask),take(n-1,xs)),
                    if mask[n-1] then xs[n-1] else toInteger(0) end)
            have integerSum(masked(mask,xs))==
                integerSum(masked(take(n-1,mask),take(n-1,xs)))+
                (if mask[n-1] then xs[n-1] else toInteger(0) end) by arithmetic
            case mask[n-1] do
                have compress(mask,xs)==concat(compress(take(n-1,mask),take(n-1,xs)),[xs[n-1]]) by arithmetic
                have integerSum(concat(compress(take(n-1,mask),take(n-1,xs)),[xs[n-1]]))==
                    integerSum(compress(take(n-1,mask),take(n-1,xs)))+xs[n-1]
                    by integerSumAppend(compress(take(n-1,mask),take(n-1,xs)),xs[n-1])
                have integerSum(compress(mask,xs))==
                    integerSum(compress(take(n-1,mask),take(n-1,xs)))+xs[n-1] by arithmetic
                show integerSum(compress(mask,xs))==integerSum(masked(mask,xs)) by arithmetic
            else
                have compress(mask,xs)==compress(take(n-1,mask),take(n-1,xs)) by arithmetic
                show integerSum(compress(mask,xs))==integerSum(masked(mask,xs)) by arithmetic
            end
        end
    end
end

export theorem maskedTotal[n:Nat](mask:Array[Bool,n],xs:Array[Integer,n],parts:Array[Integer,n]):
    rank(select,(0,0,0))(mask,xs,0)==parts implies sum(compress(mask,xs))==sum(parts)
proof
    assume rank(select,(0,0,0))(mask,xs,0)==parts
    have masked(mask,xs)==parts by arithmetic
    have sum(parts)==integerSum(parts) by integerSumDefinition(parts)
    calc
        sum(compress(mask,xs))
        == integerSum(compress(mask,xs)) by integerSumDefinition(compress(mask,xs))
        == integerSum(masked(mask,xs)) by maskedSumObserver(mask,xs)
        == integerSum(parts) by arithmetic
        == sum(parts) by arithmetic
    end
end

export theorem maskedSum[n:Nat](mask:Array[Bool,n],xs:Array[Integer,n]):
    sum(compress(mask,xs))==sum(rank(select,(0,0,0))(mask,xs,0))
proof
    show sum(compress(mask,xs))==sum(rank(select,(0,0,0))(mask,xs,0))
        by maskedTotal(mask,xs,rank(select,(0,0,0))(mask,xs,0))
end

export theorem positiveSum[n:Nat](xs:Array[Integer,n]):
    sum(compress(xs>0,xs))==sum(rank(max,(0,0))(0,xs))
proof
    have rank(select,(0,0,0))(xs>0,xs,0)==rank(max,(0,0))(0,xs) by arithmetic
    show sum(compress(xs>0,xs))==sum(rank(max,(0,0))(0,xs))
        by maskedTotal(xs>0,xs,rank(max,(0,0))(0,xs))
end

export theorem sumAppend[n:Nat](xs:Array[Integer,n],y:Integer):
    sum(concat(xs,[y]))==sum(xs)+y
proof
    have integerSum(concat(xs,[y]))==integerSum(xs)+y by integerSumAppend(xs,y)
    have sum(concat(xs,[y]))==integerSum(concat(xs,[y])) by integerSumDefinition(concat(xs,[y]))
    have sum(xs)==integerSum(xs) by integerSumDefinition(xs)
    show sum(concat(xs,[y]))==sum(xs)+y by arithmetic
end

theorem distributeTwice[n: Nat](x: Array[Integer,n],y: Array[Integer,n]):
    (x+y)*2 == x*2+y*2
proof
    calc
        (x+y)*2
        == x*2+y*2 by arithmetic
    end
end

theorem mapComposition[n: Nat](x: Array[Integer,n]):
    map(fun(v:Integer)=>v*2,map(fun(v:Integer)=>v+1,x))
    == map(fun(v:Integer)=>(v+1)*2,x)
proof
    calc
        map(fun(v:Integer)=>v*2,map(fun(v:Integer)=>v+1,x))
        == map(fun(v:Integer)=>(v+1)*2,x) by arithmetic
    end
end

export theorem sumPrefixStep[n:Nat](xs:Array[Integer,n],i:Nat):
    i<n implies sum(take(i+1,xs))==sum(take(i,xs))+xs[i]
proof
    assume i<n
    show sum(take(i+1,xs))==sum(take(i,xs))+xs[i] by sumAppend(take(i,xs),xs[i])
end

export theorem positivePrefixStep[n:Nat](xs:Array[Integer,n],i:Nat):
    i<n implies sum(rank(max,(0,0))(0,take(i+1,xs)))==
        sum(rank(max,(0,0))(0,take(i,xs)))+max(0,xs[i])
proof
    assume i<n
    have positiveParts(take(i+1,xs))==
        concat(positiveParts(take(i,xs)),[max(0,xs[i])]) by arithmetic
    have integerSum(concat(positiveParts(take(i,xs)),[max(0,xs[i])]))==
        integerSum(positiveParts(take(i,xs)))+max(0,xs[i])
        by integerSumAppend(positiveParts(take(i,xs)),max(0,xs[i]))
    have integerSum(positiveParts(take(i+1,xs)))==
        integerSum(positiveParts(take(i,xs)))+max(0,xs[i]) by arithmetic
    show sum(rank(max,(0,0))(0,take(i+1,xs)))==
        sum(rank(max,(0,0))(0,take(i,xs)))+max(0,xs[i]) by arithmetic
end

theorem sumLeftObserver[n:Nat](xs:Array[Integer,n]):
    integerSum(xs)==foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs)
proof
    induct xs do
        case empty do
            show integerSum(xs)==foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs) by arithmetic
        end
        case append do
            have integerSum(take(n-1,xs))==
                foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(n-1,xs)) by induction
            have integerSum(concat(take(n-1,xs),[xs[n-1]]))==
                integerSum(take(n-1,xs))+xs[n-1] by integerSumAppend(take(n-1,xs),xs[n-1])
            have integerSum(xs)==integerSum(concat(take(n-1,xs),[xs[n-1]])) by arithmetic
            have foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs)==
                foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),take(n-1,xs))+xs[n-1] by arithmetic
            show integerSum(xs)==foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs) by arithmetic
        end
    end
end

export theorem sumLeft[n:Nat](xs:Array[Integer,n]):
    sum(xs)==foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs)
proof
    have sum(xs)==integerSum(xs) by integerSumDefinition(xs)
    have integerSum(xs)==foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs) by sumLeftObserver(xs)
    show sum(xs)==foldl(fun(a:Integer,b:Integer)=>a+b,toInteger(0),xs) by arithmetic
end
