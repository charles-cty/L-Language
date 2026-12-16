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
