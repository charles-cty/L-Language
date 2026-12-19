import "../stdlib/extrema_laws.l" as Extrema

theorem shiftedNonnegative[n:Nat](input:Array[Integer,n],offset:Integer):
    n>0 implies (all(offset+input>=0) iff offset>=-minimum(input))
proof
    show n>0 implies (all(offset+input>=0) iff offset>=-minimum(input))
        by Extrema::offsetBound(input,offset)
end

fun main() => (result:(I64,I64))
    ensures result==(-7,11)
do
    return (minimum([3,-7,11]),maximum([3,-7,11]))
end
