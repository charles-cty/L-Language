fn requiredOpening[n: Nat](changes: Integer[n])
    returns (opening: Integer)
    ensures opening >= 0
do
    let prefixes = concat([0],sums(changes))
    return -minimum(prefixes)
end

fn main() returns (r: Integer) do
    return requiredOpening([-4,7,-5])
end
