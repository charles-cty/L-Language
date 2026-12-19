import "../stdlib/ordering_laws.l" as OrderingLaws

theorem selectedOrder[n:Nat](input:Array[Integer,n],mask:Array[Bool,n]):
    sorted(input) implies sorted(compress(mask,input))
proof
    assume sorted(input)
    show sorted(compress(mask,input)) by OrderingLaws::selected(input,mask)
end

fun orderedPair[n:Nat](input:Array[I64,n],left:Nat,right:Nat)
    requires sorted(input)
    requires left<right
    requires right<n
    ensures input[left]<=input[right]
do
end

fun main() => (result:Array[I64,3])
    ensures sorted(result)
do
    let values = [-4,0,7,7]
    have forall i in iota(4). forall j in iota(4). i<j implies values[i]<=values[j] by arithmetic
    let selected = compress([true,false,true,true],values)
    have forall i in iota(size(selected)). forall j in iota(size(selected)).
        i<j implies selected[i]<=selected[j] by arithmetic
    return selected
end
