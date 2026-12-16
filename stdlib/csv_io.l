module CsvIO
import "csv.l" as C

export type Error = ReadError(String) | ParseError(C::Error)
                  | OutputLimit(Nat) | WriteError(String)

signature fun normalize(source:String,destination:String,limit:Nat)
    => (result:Result[Nat,Error]) effects {files,div,trap}
end

fun normalize(source:String,destination:String,limit:Nat)
    => (result:Result[Nat,Error]) effects {files,div,trap}
do
    return match perform files.tryRead(source) with
        Err(reason)=>Err(ReadError(reason))
        Ok(input)=>match C::parse(input) with
            Err(error)=>Err(ParseError(error))
            Ok(table)=>match C::encode(table,limit) with
                Err(required)=>Err(OutputLimit(required))
                Ok(output)=>match perform files.tryWrite(destination,output) with
                    Err(reason)=>Err(WriteError(reason))
                    Ok(done)=>Ok(size(output))
                end
            end
        end
    end
end
