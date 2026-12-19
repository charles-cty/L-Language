import "../stdlib/array_laws.l" as ArrayLaws
import "../stdlib/reduction_laws.l" as ReductionLaws

fun requiredOpening[n: Nat](changes: Array[Integer,n])
    => (opening: Integer)
    ensures opening >= 0
    ensures opening == -minimum(concat([0],sums(changes)))
    ensures all(opening+concat([0],sums(changes))>=0)
do
    let prefixes = concat([0],sums(changes))
    have minimum(prefixes)<=prefixes[0] by ReductionLaws::minimumLeFirst(prefixes)
    have (forall value in prefixes. value>=minimum(prefixes)) iff minimum(prefixes)>=minimum(prefixes)
        by ReductionLaws::minimumLowerBound(prefixes,minimum(prefixes))
    have all(-minimum(prefixes)+prefixes>=0) by arithmetic
    return -minimum(prefixes)
end

theorem openingCondition[n:Nat](changes:Array[Integer,n],balance:Integer):
    all(balance+concat([0],sums(changes))>=0)
    iff balance>=-minimum(concat([0],sums(changes)))
proof
    calc
        all(balance+concat([0],sums(changes))>=0)
        iff (forall value in concat([0],sums(changes)). value>=-balance) by arithmetic
        iff (minimum(concat([0],sums(changes)))>=-balance)
            by ReductionLaws::minimumLowerBound(concat([0],sums(changes)),-balance)
        iff (balance>=-minimum(concat([0],sums(changes)))) by arithmetic
    end
end

fun applyChanges[n:Nat](changes:Array[Integer,n],opening:Integer)
    => (balance:Integer)
    effects {} requires all(opening+concat([0],sums(changes))>=0)
    ensures balance==opening+sum(changes)
    ensures balance>=0
do
    var i:Nat=0
    var current=opening
    while i<n
        invariant i<=n
        invariant current==opening+sum(take(i,changes))
        invariant current>=0
        decreases n-i
    do
        have opening+concat([0],sums(changes))[i+1]>=0 by arithmetic
        have sum(take(i+1,changes))==sum(take(i,changes))+changes[i]
            by ArrayLaws::sumPrefixStep(changes,i)
        current:=current+changes[i]
        i:=i+1
    end
    return current
end

fun main() => (r: Integer) do
    return requiredOpening([-4,7,-5])
end
