module ReductionLaws

// These value equations use the same ordered fold definitions as execution.
// They do not assert equality of allocation or step budgets.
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
    all(xs)==foldl(boolAnd,true,xs)
proof
    show all(xs)==foldl(boolAnd,true,xs) by auto
end

export theorem anyDefinition[n:Nat](xs:Array[Bool,n]):
    any(xs)==foldl(boolOr,false,xs)
proof
    show any(xs)==foldl(boolOr,false,xs) by auto
end

export theorem minimumDefinition[n:Nat](xs:Array[Integer,n]):
    n>0 implies minimum(xs)==foldl(min,xs[0],xs)
proof
    assume n>0
    show minimum(xs)==foldl(min,xs[0],xs) by auto
end

export theorem maximumDefinition[n:Nat](xs:Array[Integer,n]):
    n>0 implies maximum(xs)==foldl(max,xs[0],xs)
proof
    assume n>0
    show maximum(xs)==foldl(max,xs[0],xs) by auto
end

export theorem prefixDefinition[n:Nat](xs:Array[Integer,n],index:Nat):
    index<n implies sums(xs)[index]==foldr(add,toInteger(0),take(index+1,xs))
proof
    assume index<n
    show sums(xs)[index]==foldr(add,toInteger(0),take(index+1,xs)) by auto
end
