// The proof of this rule uses only the vector constructors and scalar arithmetic.
rewrite theorem maskedSum[n:Nat](mask:Bool[n],x:Integer[n]):
    sum(compress(mask,x))==sum(select(mask,x,0))
proof
    induct (mask,x) by auto
end
