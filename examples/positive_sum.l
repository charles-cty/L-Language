fn sumPositive[n: Nat](x: Integer[n])
    returns (s: Integer)
    ensures s == sum(compress(x > 0, x))
do
    return sum(max(0, x))
end

fn main() returns (r: Integer)
    ensures r == 6
do
    return sumPositive([-2,3,0,3])
end
