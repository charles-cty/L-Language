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
