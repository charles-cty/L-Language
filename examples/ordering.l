import "../stdlib/ordering_laws.l" as Ordering

theorem selectedOrder[n:Nat](input:Array[Integer,n],mask:Array[Bool,n]):
    sorted(input) implies sorted(compress(mask,input))
proof
    assume sorted(input)
    show sorted(compress(mask,input)) by Ordering::selected(input,mask)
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
    return compress([true,false,true,true],sort([7,-4,0,7]))
end
