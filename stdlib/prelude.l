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

fun all[n:Nat](xs:Array[Bool,n]) => (r:Bool) do
    return forall x in xs. x
end

fun any[n:Nat](xs:Array[Bool,n]) => (r:Bool) do
    return exists x in xs. x
end

// Capability signatures and their standard implementations.
implicit signature Add[T] pointwise do
    fun add(x:T,y:T) => (result:T) end
end
implicit signature Sub[T] pointwise do
    fun sub(x:T,y:T) => (result:T) end
end
implicit signature Mul[T] pointwise do
    fun mul(x:T,y:T) => (result:T) end
end
implicit signature Div[T] pointwise do
    fun divide(x:T,y:T) => (result:T) end
end
implicit signature Neg[T] pointwise do
    fun neg(x:T) => (result:T) end
end
implicit signature Ord[T] do
    fun lt(x:T,y:T) => (result:Bool) effects {} end
    fun le(x:T,y:T) => (result:Bool) effects {} end
    fun gt(x:T,y:T) => (result:Bool) effects {} end
    fun ge(x:T,y:T) => (result:Bool) effects {} end
end
implicit signature Eq[T] structural do
    fun equal(x:T,y:T) => (result:Bool) end
end
implicit signature FromInteger[T] do
    fun fromInteger(x:I64) => (result:T) end
end
implicit signature ToInteger[T] do
    fun toInteger(x:T) => (result:Integer) end
end
implicit module NatAdd : Add[Nat] do
    fun add(x:Nat,y:Nat) => (r:Nat) do return x+y end
end

implicit module I64Add : Add[I64] do
    fun add(x:I64,y:I64) => (r:I64) do return x+y end
end

implicit module IntegerAdd : Add[Integer] do
    fun add(x:Integer,y:Integer) => (r:Integer) do return x+y end
end

implicit module NatSub : Sub[Nat] do
    fun sub(x:Nat,y:Nat) => (r:Nat) do return x-y end
end

implicit module I64Sub : Sub[I64] do
    fun sub(x:I64,y:I64) => (r:I64) do return x-y end
end

implicit module IntegerSub : Sub[Integer] do
    fun sub(x:Integer,y:Integer) => (r:Integer) do return x-y end
end

implicit module NatMul : Mul[Nat] do
    fun mul(x:Nat,y:Nat) => (r:Nat) do return x*y end
end

implicit module I64Mul : Mul[I64] do
    fun mul(x:I64,y:I64) => (r:I64) do return x*y end
end

implicit module IntegerMul : Mul[Integer] do
    fun mul(x:Integer,y:Integer) => (r:Integer) do return x*y end
end

implicit module NatDiv : Div[Nat] do
    fun divide(x:Nat,y:Nat) => (r:Nat) do return x/y end
end

implicit module I64Div : Div[I64] do
    fun divide(x:I64,y:I64) => (r:I64) do return x/y end
end

implicit module IntegerDiv : Div[Integer] do
    fun divide(x:Integer,y:Integer) => (r:Integer) do return x/y end
end

implicit module I64Neg : Neg[I64] do
    fun neg(x:I64) => (r:I64) do return -x end
end

implicit module IntegerNeg : Neg[Integer] do
    fun neg(x:Integer) => (r:Integer) do return -x end
end

implicit module NatOrd : Ord[Nat] do
    fun lt(x:Nat,y:Nat) => (r:Bool) effects {} do return x<y end
    fun le(x:Nat,y:Nat) => (r:Bool) effects {} do return x<=y end
    fun gt(x:Nat,y:Nat) => (r:Bool) effects {} do return x>y end
    fun ge(x:Nat,y:Nat) => (r:Bool) effects {} do return x>=y end
end

implicit module I64Ord : Ord[I64] do
    fun lt(x:I64,y:I64) => (r:Bool) effects {} do return x<y end
    fun le(x:I64,y:I64) => (r:Bool) effects {} do return x<=y end
    fun gt(x:I64,y:I64) => (r:Bool) effects {} do return x>y end
    fun ge(x:I64,y:I64) => (r:Bool) effects {} do return x>=y end
end

implicit module IntegerOrd : Ord[Integer] do
    fun lt(x:Integer,y:Integer) => (r:Bool) effects {} do return x<y end
    fun le(x:Integer,y:Integer) => (r:Bool) effects {} do return x<=y end
    fun gt(x:Integer,y:Integer) => (r:Bool) effects {} do return x>y end
    fun ge(x:Integer,y:Integer) => (r:Bool) effects {} do return x>=y end
end

implicit module NatEq : Eq[Nat] do
    fun equal(x:Nat,y:Nat) => (r:Bool) do return x==y end
end

implicit module I64Eq : Eq[I64] do
    fun equal(x:I64,y:I64) => (r:Bool) do return x==y end
end

implicit module IntegerEq : Eq[Integer] do
    fun equal(x:Integer,y:Integer) => (r:Bool) do return x==y end
end

implicit module BoolEq : Eq[Bool] do
    fun equal(x:Bool,y:Bool) => (r:Bool) do return x==y end
end

implicit module StringEq : Eq[String] do
    fun equal(x:String,y:String) => (r:Bool) do return x==y end
end

implicit module UnitEq : Eq[()] do
    fun equal(x:(),y:()) => (r:Bool) do return x==y end
end

implicit module NatFromInteger : FromInteger[Nat] do
    fun fromInteger(x:I64) => (r:Nat) do return coreNat(x) end
end

implicit module I64FromInteger : FromInteger[I64] do
    fun fromInteger(x:I64) => (r:I64) do return x end
end

implicit module IntegerFromInteger : FromInteger[Integer] do
    fun fromInteger(x:I64) => (r:Integer) do return coreInteger(x) end
end

implicit module NatToInteger : ToInteger[Nat] do
    fun toInteger(x:Nat) => (r:Integer) do return coreInteger(x) end
end

implicit module I64ToInteger : ToInteger[I64] do
    fun toInteger(x:I64) => (r:Integer) do return coreInteger(x) end
end

implicit module IntegerToInteger : ToInteger[Integer] do
    fun toInteger(x:Integer) => (r:Integer) do return x end
end

implicit module BoolToInteger : ToInteger[Bool] do
    fun toInteger(x:Bool) => (r:Integer) do return if x then 1 else 0 end end
end

fun add[T:Add](x:T,y:T) => (r:T) do return Add.add(x,y) end

fun sub[T:Sub](x:T,y:T) => (r:T) do return Sub.sub(x,y) end

fun mul[T:Mul](x:T,y:T) => (r:T) do return Mul.mul(x,y) end

fun min[T:Ord](x:T,y:T) => (r:T) effects {} do return if x<y then x else y end end

fun max[T:Ord](x:T,y:T) => (r:T) effects {} do return if x<y then y else x end end

fun eq[T:Eq](x:T,y:T) => (r:Bool) do return Eq.equal(x,y) end

fun toInteger[T:ToInteger](x:T) => (r:Integer) do return ToInteger.toInteger(x) end

fun boolNot(x:Bool) => (r:Bool) do return not x end

fun boolAnd(x:Bool,y:Bool) => (r:Bool) do return x and y end

fun boolOr(x:Bool,y:Bool) => (r:Bool) do return x or y end

fun select[T](mask:Bool,yes:T,no:T) => (r:T) do return if mask then yes else no end end

fun map[A,B,n:Nat](f:fn(A)->B effects {},xs:Array[A,n]) => (r:Array[B,n]) effects {} do
    return tabulate([n],fun(i:Nat)=>f(xs[i]))
end

fun reverse[T,n:Nat](xs:Array[T,n]) => (r:Array[T,n]) effects {} do
    return tabulate([n],fun(i:Nat)=>xs[n-1-i])
end

// Vector algorithms use the dictionaries selected at each call.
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
    return tabulate([n],fun(i:Nat)=>foldr(add,seed,take(i+1,xs)))
end

fun minimum[T:Ord,n:Nat](xs:Array[T,n]) => (r:T) do
    return foldl(min,xs[0],drop(1,xs))
end

fun maximum[T:Ord,n:Nat](xs:Array[T,n]) => (r:T) do
    return foldl(max,xs[0],drop(1,xs))
end

fun sorted[T:Ord,n:Nat](xs:Array[T,n]) => (r:Bool) effects {} do
    return forall i in iota(n). forall j in iota(n). i<j implies not (xs[j]<xs[i])
end

// A strict weak order on the input values.
fun lawfulOrder[T:Ord,n:Nat](xs:Array[T,n]) => (r:Bool) effects {} do
    return
        (forall a in iota(n). forall b in iota(n). xs[a]<xs[b] implies not (xs[b]<xs[a]))
        and
        (forall a in iota(n). forall b in iota(n). forall c in iota(n).
            (not (xs[b]<xs[a]) and not (xs[c]<xs[b])) implies not (xs[c]<xs[a]))
end
