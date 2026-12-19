module ReductionLaws

// These equations describe the result of each library definition.
export theorem sumDefinition[n:Nat](xs:Array[Integer,n]):
    sum(xs)==foldr(add,toInteger(0),xs)
proof
    show sum(xs)==foldr(add,toInteger(0),xs) by auto
end

export theorem productDefinition[n:Nat](xs:Array[Integer,n]):
    product(xs)==foldr(mul,toInteger(1),xs)
proof
    show product(xs)==foldr(mul,toInteger(1),xs) by auto
end

export theorem allDefinition[n:Nat](xs:Array[Bool,n]):
    all(xs)==(forall x in xs. x)
proof
    show all(xs)==(forall x in xs. x) by auto
end

export theorem anyDefinition[n:Nat](xs:Array[Bool,n]):
    any(xs)==(exists x in xs. x)
proof
    show any(xs)==(exists x in xs. x) by auto
end

export theorem minimumDefinition[n:Nat](xs:Array[Integer,n]):
    n>0 implies minimum(xs)==foldl(min,xs[0],drop(1,xs))
proof
    assume n>0
    show minimum(xs)==foldl(min,xs[0],drop(1,xs)) by auto
end

export theorem maximumDefinition[n:Nat](xs:Array[Integer,n]):
    n>0 implies maximum(xs)==foldl(max,xs[0],drop(1,xs))
proof
    assume n>0
    show maximum(xs)==foldl(max,xs[0],drop(1,xs)) by auto
end

export theorem prefixDefinition[n:Nat](xs:Array[Integer,n],index:Nat):
    index<n implies sums(xs)[index]==foldr(add,toInteger(0),take(index+1,xs))
proof
    assume index<n
    show sums(xs)[index]==foldr(add,toInteger(0),take(index+1,xs)) by auto
end

theorem foldMinimumLeSeed[n:Nat](xs:Array[Integer,n],seed:Integer):
    foldl(min,seed,xs)<=seed
proof
    induct xs do
        case empty do
            show foldl(min,seed,xs)<=seed by arithmetic
        end
        case append do
            have foldl(min,seed,take(n-1,xs))<=seed by induction
            show foldl(min,seed,xs)<=seed by arithmetic
        end
    end
end

theorem foldMaximumGeSeed[n:Nat](xs:Array[Integer,n],seed:Integer):
    foldl(max,seed,xs)>=seed
proof
    induct xs do
        case empty do
            show foldl(max,seed,xs)>=seed by arithmetic
        end
        case append do
            have foldl(max,seed,take(n-1,xs))>=seed by induction
            show foldl(max,seed,xs)>=seed by arithmetic
        end
    end
end

export theorem minimumLeFirst[n:Nat](xs:Array[Integer,n]):
    n>0 implies minimum(xs)<=xs[0]
proof
    assume n>0
    have foldl(min,xs[0],drop(1,xs))<=xs[0] by foldMinimumLeSeed(drop(1,xs),xs[0])
    show minimum(xs)<=xs[0] by arithmetic
end

export theorem maximumGeFirst[n:Nat](xs:Array[Integer,n]):
    n>0 implies maximum(xs)>=xs[0]
proof
    assume n>0
    have foldl(max,xs[0],drop(1,xs))>=xs[0] by foldMaximumGeSeed(drop(1,xs),xs[0])
    show maximum(xs)>=xs[0] by arithmetic
end

theorem foldMinimumLeItem[n:Nat](xs:Array[Integer,n],seed:Integer,i:Nat):
    foldl(min,seed,xs)<=(if i<n then xs[i] else seed end)
proof
    induct xs do
        case empty do
            show foldl(min,seed,xs)<=(if i<n then xs[i] else seed end) by arithmetic
        end
        case append do
            have foldl(min,seed,take(n-1,xs))<=
                (if i<n-1 then take(n-1,xs)[i] else seed end) by induction
            show foldl(min,seed,xs)<=(if i<n then xs[i] else seed end) by arithmetic
        end
    end
end

theorem foldMaximumGeItem[n:Nat](xs:Array[Integer,n],seed:Integer,i:Nat):
    foldl(max,seed,xs)>=(if i<n then xs[i] else seed end)
proof
    induct xs do
        case empty do
            show foldl(max,seed,xs)>=(if i<n then xs[i] else seed end) by arithmetic
        end
        case append do
            have foldl(max,seed,take(n-1,xs))>=
                (if i<n-1 then take(n-1,xs)[i] else seed end) by induction
            show foldl(max,seed,xs)>=(if i<n then xs[i] else seed end) by arithmetic
        end
    end
end

export theorem minimumLeItem[n:Nat](xs:Array[Integer,n],i:Nat):
    i<n implies minimum(xs)<=xs[i]
proof
    assume i<n
    case i==0 do
        have minimum(xs)<=xs[0] by minimumLeFirst(xs)
        show minimum(xs)<=xs[i] by arithmetic
    else
        have i-1<size(drop(1,xs)) by arithmetic
        have drop(1,xs)[i-1]==xs[i] by arithmetic
        have foldl(min,xs[0],drop(1,xs))<=
            (if i-1<size(drop(1,xs)) then drop(1,xs)[i-1] else xs[0] end)
            by foldMinimumLeItem(drop(1,xs),xs[0],i-1)
        have foldl(min,xs[0],drop(1,xs))<=xs[i] by arithmetic
        show minimum(xs)<=xs[i] by arithmetic
    end
end

export theorem maximumGeItem[n:Nat](xs:Array[Integer,n],i:Nat):
    i<n implies maximum(xs)>=xs[i]
proof
    assume i<n
    case i==0 do
        have maximum(xs)>=xs[0] by maximumGeFirst(xs)
        show maximum(xs)>=xs[i] by arithmetic
    else
        have i-1<size(drop(1,xs)) by arithmetic
        have drop(1,xs)[i-1]==xs[i] by arithmetic
        have foldl(max,xs[0],drop(1,xs))>=
            (if i-1<size(drop(1,xs)) then drop(1,xs)[i-1] else xs[0] end)
            by foldMaximumGeItem(drop(1,xs),xs[0],i-1)
        have foldl(max,xs[0],drop(1,xs))>=xs[i] by arithmetic
        show maximum(xs)>=xs[i] by arithmetic
    end
end
theorem foldMinimumAtLeast[n:Nat](xs:Array[Integer,n],seed:Integer,b:Integer):
    seed>=b implies (forall value in xs. value>=b) implies foldl(min,seed,xs)>=b
proof
    assume seed>=b
    assume forall value in xs. value>=b
    induct xs do
        case empty do
            show foldl(min,seed,xs)>=b by arithmetic
        end
        case append do
            have forall value in take(n-1,xs). value>=b by arithmetic
            have foldl(min,seed,take(n-1,xs))>=b by induction
            have xs[n-1]>=b by arithmetic
            show foldl(min,seed,xs)>=b by arithmetic
        end
    end
end

theorem foldMinimumGivesBound[n:Nat](xs:Array[Integer,n],seed:Integer,b:Integer):
    foldl(min,seed,xs)>=b implies (forall value in xs. value>=b)
proof
    assume foldl(min,seed,xs)>=b
    induct xs do
        case empty do
            show (forall value in xs. value>=b) by arithmetic
        end
        case append do
            have foldl(min,seed,take(n-1,xs))>=b by arithmetic
            have (forall value in take(n-1,xs). value>=b) by induction
            have xs[n-1]>=b by arithmetic
            show (forall value in xs. value>=b) by arithmetic
        end
    end
end

export theorem minimumLowerBound[n:Nat](xs:Array[Integer,n],b:Integer):
    n>0 implies ((forall value in xs. value>=b) iff minimum(xs)>=b)
proof
    assume n>0
    have (forall value in xs. value>=b) implies minimum(xs)>=b proof
        assume forall value in xs. value>=b
        have xs[0]>=b by arithmetic
        have forall value in drop(1,xs). value>=b by arithmetic
        have foldl(min,xs[0],drop(1,xs))>=b by foldMinimumAtLeast(drop(1,xs),xs[0],b)
        show minimum(xs)>=b by arithmetic
    end
    have minimum(xs)>=b implies (forall value in xs. value>=b) proof
        assume minimum(xs)>=b
        have foldl(min,xs[0],drop(1,xs))>=b by arithmetic
        have forall value in drop(1,xs). value>=b by foldMinimumGivesBound(drop(1,xs),xs[0],b)
        have minimum(xs)<=xs[0] by minimumLeFirst(xs)
        have xs[0]>=b by arithmetic
        have forall i in iota(n). xs[i]==(if i==0 then xs[0] else drop(1,xs)[i-1] end) by arithmetic
        have forall i in iota(n). (if i==0 then xs[0] else drop(1,xs)[i-1] end)>=b by arithmetic
        show (forall value in xs. value>=b) by arithmetic
    end
    show (forall value in xs. value>=b) iff minimum(xs)>=b by arithmetic
end

theorem foldMaximumAtMost[n:Nat](xs:Array[Integer,n],seed:Integer,b:Integer):
    seed<=b implies (forall value in xs. value<=b) implies foldl(max,seed,xs)<=b
proof
    assume seed<=b
    assume forall value in xs. value<=b
    induct xs do
        case empty do
            show foldl(max,seed,xs)<=b by arithmetic
        end
        case append do
            have forall value in take(n-1,xs). value<=b by arithmetic
            have foldl(max,seed,take(n-1,xs))<=b by induction
            have xs[n-1]<=b by arithmetic
            show foldl(max,seed,xs)<=b by arithmetic
        end
    end
end

theorem foldMaximumGivesBound[n:Nat](xs:Array[Integer,n],seed:Integer,b:Integer):
    foldl(max,seed,xs)<=b implies (forall value in xs. value<=b)
proof
    assume foldl(max,seed,xs)<=b
    induct xs do
        case empty do
            show (forall value in xs. value<=b) by arithmetic
        end
        case append do
            have foldl(max,seed,take(n-1,xs))<=b by arithmetic
            have (forall value in take(n-1,xs). value<=b) by induction
            have xs[n-1]<=b by arithmetic
            show (forall value in xs. value<=b) by arithmetic
        end
    end
end

export theorem maximumUpperBound[n:Nat](xs:Array[Integer,n],b:Integer):
    n>0 implies ((forall value in xs. value<=b) iff maximum(xs)<=b)
proof
    assume n>0
    have (forall value in xs. value<=b) implies maximum(xs)<=b proof
        assume forall value in xs. value<=b
        have xs[0]<=b by arithmetic
        have forall value in drop(1,xs). value<=b by arithmetic
        have foldl(max,xs[0],drop(1,xs))<=b by foldMaximumAtMost(drop(1,xs),xs[0],b)
        show maximum(xs)<=b by arithmetic
    end
    have maximum(xs)<=b implies (forall value in xs. value<=b) proof
        assume maximum(xs)<=b
        have foldl(max,xs[0],drop(1,xs))<=b by arithmetic
        have forall value in drop(1,xs). value<=b by foldMaximumGivesBound(drop(1,xs),xs[0],b)
        have maximum(xs)>=xs[0] by maximumGeFirst(xs)
        have xs[0]<=b by arithmetic
        have forall i in iota(n). xs[i]==(if i==0 then xs[0] else drop(1,xs)[i-1] end) by arithmetic
        have forall i in iota(n). (if i==0 then xs[0] else drop(1,xs)[i-1] end)<=b by arithmetic
        show (forall value in xs. value<=b) by arithmetic
    end
    show (forall value in xs. value<=b) iff maximum(xs)<=b by arithmetic
end
