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
implicit signature Add[T] intrinsic [Nat,I64,Integer] do
    fun add(x:T,y:T) => (result:T) end
end
implicit signature Sub[T] intrinsic [Nat,I64,Integer] do
    fun sub(x:T,y:T) => (result:T) end
end
implicit signature Mul[T] intrinsic [Nat,I64,Integer] do
    fun mul(x:T,y:T) => (result:T) end
end
implicit signature Div[T] intrinsic [Nat,I64,Integer] do
    fun divide(x:T,y:T) => (result:T) end
end
implicit signature Neg[T] intrinsic [I64,Integer] do
    fun neg(x:T) => (result:T) end
end
implicit signature Ord[T] intrinsic [Nat,I64,Integer] do
    fun lt(x:T,y:T) => (result:Bool) end
    fun le(x:T,y:T) => (result:Bool) end
    fun gt(x:T,y:T) => (result:Bool) end
    fun ge(x:T,y:T) => (result:Bool) end
end
implicit signature Eq[T] intrinsic [Nat,I64,Integer,Bool,String,()] do
    fun equal(x:T,y:T) => (result:Bool) end
end
implicit signature FromInteger[T] intrinsic [Nat,I64,Integer] do
    fun fromInteger(x:I64) => (result:T) end
end
implicit signature ToInteger[T] intrinsic [Nat,I64,Integer,Bool] do
    fun toInteger(x:T) => (result:Integer) end
end
implicit signature Min[T] intrinsic [Nat,I64,Integer] do
    fun min(x:T,y:T) => (result:T) end
end
implicit signature Max[T] intrinsic [Nat,I64,Integer] do
    fun max(x:T,y:T) => (result:T) end
end
