import "../stdlib/csv_io.l" as IO

fun normalize(source:String,destination:String,limit:Nat)
    => (result:Result[Nat,IO::Error]) effects {files}
do
    return IO::normalize(source,destination,limit)
end
