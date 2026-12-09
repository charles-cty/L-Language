fn decimalValue[n:Nat](digits:I64[n]) returns (r:I64)
    requires all(digits >= 0)
    requires all(digits <= 9)
do
    return foldl(fn(acc:I64,digit:I64) => acc*10+digit,0,digits)
end

fn main() returns (r:I64) do
    return decimalValue([2,0,2,6])
end
