fun rowDifference(row:Array[I64,3]) => (r:I64) do
    return row[2]-row[0]
end

fun main() => (r:Array[I64,2,3]) do
    let rows:Array[I64,2,3]=reshape([2,3],[1,3,9,2,5,10])
    let differences=rank(rowDifference,1)(rows)
    return rank(fun(a,b)=>a+b,(1,0))(rows,differences)
end
