// Grant this entry the host file capability. Paths are UTF-8 strings.
fun copyBytes(source:String,destination:String) => (count:Nat)
    effects {files,div,trap}
do
    let bytes:Bytes = perform files.read(source)
    perform files.write(destination,bytes)
    return size(bytes)
end
