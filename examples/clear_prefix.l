fun clearPrefix[n:Nat](x:Array[I64,n],k:Nat) => (r:Array[I64,n])
    requires k <= n
    ensures drop(k,r) == drop(k,x)
do
    var a = x
    borrow splitMut(a,k) as (left,right) do
        assert independent(left,right)
        fill(left,0)
    end
    return a
end

fun main() => (r:Array[I64,3])
do
    return clearPrefix([5,6,7],1)
end
