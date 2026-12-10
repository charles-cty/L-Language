fn identity[m:Nat,n:Nat](x:I64[m,n]) returns (r:I64[m,n])
    ensures r==x
    ensures r==rank(fn(row:I64[n])=>row,1)(x)
do
    return rank(fn(value:I64)=>value,0)(x)
end

fn main() returns (r:I64[2,3]) do
    return identity(reshape([2,3],[1,3,9,2,5,10]))
end
