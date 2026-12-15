import "../stdlib/extrema_laws.l" as Extrema

theorem shiftedNonnegative[n:Nat](input:Array[Integer,n],offset:Integer):
    n>0 implies (all(offset+input>=0) iff offset>=-minimum(input))
proof
    assume n>0
    have all(input>=0) iff minimum(input)>=0 by Extrema::allNonnegative(input)
    have minimum(offset+input)==offset+minimum(input) by Extrema::minTranslation(input,offset)
    show all(offset+input>=0) iff offset>=-minimum(input) by arithmetic
end

fun main() => (result:(I64,I64))
    ensures result==(-7,11)
do
    return (minimum([3,-7,11]),maximum([3,-7,11]))
end
