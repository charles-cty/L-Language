// Grant this entry the host file capability. Paths are UTF-8 strings.
fn copyBytes(source:String,destination:String) returns (count:Nat)
    effects { files }
do
    let bytes:Bytes = perform files.read(source)
    perform files.write(destination,bytes)
    return size(bytes)
end
