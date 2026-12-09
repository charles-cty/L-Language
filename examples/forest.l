fn forestRoots[n: Nat](parent: Nat[n]) returns (roots: Nat[n]) do
    var jumps = parent
    var span: Nat = 1
    while span < n
        invariant all(jumps < n)
        decreases n-min(span,n)
    do
        jumps := jumps[jumps]
        span := span*2
    end
    return jumps
end

fn main() returns (r: Nat[5]) do
    return forestRoots([0,0,1,3,3])
end
