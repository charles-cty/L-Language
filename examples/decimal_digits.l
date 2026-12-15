fun decimalValue[n:Nat](digits:Array[I64,n]) => (r:I64)
    requires all(digits >= 0)
    requires all(digits <= 9)
do
    return foldl(fun(acc:I64,digit:I64) => acc*10+digit,0,digits)
end

fun main() => (r:I64) do
    return decimalValue([2,0,2,6])
end
