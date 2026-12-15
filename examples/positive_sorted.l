fun positiveSorted[n: Nat](x: Array[I64,n])
    => exists k: Nat. (r: Array[I64,k])
    ensures k <= n
    ensures sorted(r)
    ensures forall i in iota(k). forall j in iota(k). i<j implies r[i]<=r[j]
    ensures all(r > 0)
    ensures r == compress(sort(x) > 0, sort(x))
do
    let order = grade(x)
    let values = x[order]
    return compress(values > 0, values)
end

fun main() => exists k: Nat. (r: Array[I64,k]) do
    return positiveSorted([3,-1,3,0,2])
end
