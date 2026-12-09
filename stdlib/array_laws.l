// These calculational proofs use the trusted finite array rule set.
theorem positiveSum[n: Nat](x: Integer[n]):
    sum(compress(x > 0,x)) == sum(max(0,x))
proof
    calc
        sum(compress(x > 0,x))
        == sum(max(0,x)) by pointwiseMax
    end
end
