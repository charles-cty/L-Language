import "../stdlib/ordering.l" as Ordering

fun selectPositive[n: Nat](values: Array[I64,n])
    => exists k: Nat. (r: Array[I64,k])
    requires sorted(values)
    ensures k <= n
    ensures sorted(r)
    ensures forall i in iota(k). forall j in iota(k). i<j implies r[i]<=r[j]
    ensures all(r > 0)
    ensures r == compress(values > 0, values)
do
    have forall i in iota(n). forall j in iota(n). i<j implies values[i]<=values[j] by arithmetic
    let positives = compress(values > 0, values)
    have forall i in iota(size(positives)). forall j in iota(size(positives)).
        i<j implies positives[i]<=positives[j] by arithmetic
    return positives
end

fun positiveSorted[n: Nat](x: Array[I64,n])
    => exists k: Nat. (r: Array[I64,k])
    ensures k <= n
    ensures sorted(r)
    ensures forall i in iota(k). forall j in iota(k). i<j implies r[i]<=r[j]
    ensures all(r > 0)
do
    return selectPositive(Ordering::sort(x))
end

fun main() => exists k: Nat. (r: Array[I64,k]) do
    return positiveSorted([3,-1,3,0,2])
end
