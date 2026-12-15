fun makeOffset(amount:I64) => (r:fn(I64) -> I64) do
    region work do
        return fun(value:I64)=>value-amount
    end
end

fun transform(f:fn(I64) -> I64,x:Array[I64,3]) => (r:Array[I64,3]) do
    return rank(f,0)(x)
end

fun main() => (r:Array[I64,3]) do
    let subtract=makeOffset(7)
    return transform(subtract,[3,7,11])
end
