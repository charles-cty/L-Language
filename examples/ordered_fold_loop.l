fun subtractLoop[n:Nat](input:Array[Integer,n]) => (result:Integer)
    effects {} ensures result==foldl(sub,toInteger(0),input)
do
    var index:Nat=0
    var accumulator:Integer=0
    while index<n
        invariant index<=n
        invariant accumulator==foldl(sub,toInteger(0),take(index,input))
        decreases n-index
    do
        accumulator:=accumulator-input[index]
        index:=index+1
    end
    return accumulator
end

fun main() => (result:Integer) do
    return subtractLoop([3,-7,11])
end
