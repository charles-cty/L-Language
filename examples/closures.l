fn makeOffset(amount:I64) returns (r:I64 -> I64) do
    region work do
        return fn(value:I64)=>value-amount
    end
end

fn transform(f:I64 -> I64,x:I64[3]) returns (r:I64[3]) do
    return rank(f,0)(x)
end

fn main() returns (r:I64[3]) do
    let subtract=makeOffset(7)
    return transform(subtract,[3,7,11])
end
