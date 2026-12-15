import "../stdlib/axis_laws.l" as Axes

theorem roundTrip[a:Nat,b:Nat,c:Nat](input:Array[Integer,a,b,c]):
    permuteAxes([2,0,1],permuteAxes([1,2,0],input))==input
proof
    show permuteAxes([2,0,1],permuteAxes([1,2,0],input))==input
        by Axes::cycleInverse(input)
end

fun cycle[a:Nat,b:Nat,c:Nat](input:Array[I64,a,b,c]) => (result:Array[I64,b,c,a])
    ensures result==permuteAxes([1,2,0],input)
    ensures forall i in iota(b). forall j in iota(c). forall k in iota(a).
        result[i,j,k]==input[k,i,j]
do
    return permuteAxes([1,2,0],input)
end

fun main() => (result:Array[I64,3,1,2]) do
    return cycle(reshape([2,3,1],[3,7,11,13,17,19]))
end
