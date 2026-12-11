fn requiredOpening[n: Nat](changes: Integer[n])
    returns (opening: Integer)
    ensures opening >= 0
    ensures opening == -minimum(concat([0],sums(changes)))
    ensures all(opening+concat([0],sums(changes))>=0)
do
    let prefixes = concat([0],sums(changes))
    return -minimum(prefixes)
end

theorem openingCondition[n:Nat](changes:Integer[n],balance:Integer):
    all(balance+concat([0],sums(changes))>=0)
    iff balance>=-minimum(concat([0],sums(changes)))
proof
    show all(balance+concat([0],sums(changes))>=0)
        iff balance>=-minimum(concat([0],sums(changes))) by arithmetic
end

total fn applyChanges[n:Nat](changes:Integer[n],opening:Integer)
    returns(balance:Integer)
    requires all(opening+concat([0],sums(changes))>=0)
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
        current:=current+changes[i]
        i:=i+1
    end
    return current
end

fn main() returns (r: Integer) do
    return requiredOpening([-4,7,-5])
end
