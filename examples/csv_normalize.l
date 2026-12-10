import "../stdlib/csv_io.l" as IO

fn normalize(source:String,destination:String,limit:Nat)
    returns(result:Result[Nat,IO::Error]) effects {files}
do
    return IO::normalize(source,destination,limit)
end
