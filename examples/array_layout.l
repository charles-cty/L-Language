fn roundTrip[m:Nat,n:Nat](x:I64[m,n]) returns (r:I64[m,n])
    ensures r == x
do
    return transpose(transpose(x))
end

fn main() returns (r:I64[2,3]) do
    return roundTrip(reshape([2,3],[1,2,3,4,5,6]))
end
