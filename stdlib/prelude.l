// Standard protocols use the same declarations as application libraries.
type Result[A,E] = Ok(A) | Err(E)

effect Reader[A] do
    get: () -> A
end

effect Fail[A] do
    fail: A -> !
end

effect FileSystem do
    read: String -> Bytes
    write: (String,Bytes) -> ()
    tryRead: String -> Result[Bytes,String]
    tryWrite: (String,Bytes) -> Result[(),String]
end

// Transparent definitions. The dimension comes from the evaluated table.
fun ancestorAt[n:Nat](p:Array[Nat,n],i:Nat,k:Nat) => (r:Nat) do
    return orbitAt(p,i,k)
end

fun ancestor[n:Nat](p:Array[Nat,n],i:Nat,j:Nat) => (r:Bool) do
    return visitsWithin(p,i,j,n)
end

// Closed primitive instances. Methods are also the dictionary ABI for generic calls.
implicit signature Add[T] pointwise intrinsic [Nat,I64,Integer] do
    fun add(x:T,y:T) => (result:T) end
end
implicit signature Sub[T] pointwise intrinsic [Nat,I64,Integer] do
    fun sub(x:T,y:T) => (result:T) end
end
implicit signature Mul[T] pointwise intrinsic [Nat,I64,Integer] do
    fun mul(x:T,y:T) => (result:T) end
end
implicit signature Div[T] pointwise intrinsic [Nat,I64,Integer] do
    fun divide(x:T,y:T) => (result:T) end
end
implicit signature Neg[T] pointwise intrinsic [I64,Integer] do
    fun neg(x:T) => (result:T) end
end
implicit signature Ord[T] intrinsic [Nat,I64,Integer] do
    fun lt(x:T,y:T) => (result:Bool) end
    fun le(x:T,y:T) => (result:Bool) end
    fun gt(x:T,y:T) => (result:Bool) end
    fun ge(x:T,y:T) => (result:Bool) end
end
implicit signature Eq[T] structural intrinsic [Nat,I64,Integer,Bool,String,()] do
    fun equal(x:T,y:T) => (result:Bool) end
end
implicit signature FromInteger[T] intrinsic [Nat=checkedNat,I64=identity,Integer=toInteger] do
    fun fromInteger(x:I64) => (result:T) end
end
implicit signature ToInteger[T] intrinsic [Nat,I64,Integer,Bool] do
    fun toInteger(x:T) => (result:Integer) end
end
implicit signature Min[T] pointwise intrinsic [Nat,I64,Integer] do
    fun min(x:T,y:T) => (result:T) end
end
implicit signature Max[T] pointwise intrinsic [Nat,I64,Integer] do
    fun max(x:T,y:T) => (result:T) end
end

// Vector operations are compiled directly only when all required methods
// resolve to their primitive implementations. Other instances use these bodies.
fun sum[T:Add+FromInteger,n:Nat](xs:Array[T,n]) => (r:T) do
    let seed:T=0
    return foldr(add,seed,xs)
end

fun product[T:Mul+FromInteger,n:Nat](xs:Array[T,n]) => (r:T) do
    let seed:T=1
    return foldr(mul,seed,xs)
end

fun sums[T:Add+FromInteger,n:Nat](xs:Array[T,n]) => (r:Array[T,n]) do
    let seed:T=0
    var result:Array[T,n]=xs
    var i:Nat=0
    while i<n do
        result:=update(result,i,foldr(add,seed,take(i+1,xs)))
        i:=i+1
    end
    return result
end

fun minimum[T:Min,n:Nat](xs:Array[T,n]) => (r:T) do
    return foldl(min,xs[0],drop(1,xs))
end

fun maximum[T:Max,n:Nat](xs:Array[T,n]) => (r:T) do
    return foldl(max,xs[0],drop(1,xs))
end

fun sorted[T:Ord,n:Nat](xs:Array[T,n]) => (r:Bool) do
    var i:Nat=1
    while i<n do
        if xs[i]<xs[i-1] then return false end
        i:=i+1
    end
    return true
end

fun grade[T:Ord,n:Nat](xs:Array[T,n]) => (r:Array[Nat,n]) do
    var perm:Array[Nat,n]=iota(n)
    var i:Nat=1
    while i<n do
        var j:Nat=i
        while j>0 and xs[perm[j]]<xs[perm[j-1]] do
            let a=perm[j]
            let b=perm[j-1]
            perm:=update(update(perm,j,b),j-1,a)
            j:=j-1
        end
        i:=i+1
    end
    return perm
end

fun sort[T:Ord,n:Nat](xs:Array[T,n]) => (r:Array[T,n]) do
    let order=grade(xs)
    return xs[order]
end
