fun replace[n:Nat](x:Array[I64,n],i:Nat,value:I64) => (r:Array[I64,n])
    requires i<n
    ensures size(r)==size(x)
    ensures shape(r)==shape(x)
    ensures r[i]==value
do
    return update(x,i,value)
end

fun main() => (r:Array[I64,3]) do
    let original=[3,7,11]
    let replaced=replace(original,1,5)
    return scatter(replaced,[2,0],[13,2])
end
