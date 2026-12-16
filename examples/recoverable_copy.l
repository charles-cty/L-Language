fun tryCopy(source:String,destination:String) => (r:Result[Nat,String])
    effects {files,div,trap}
do
    let attempt = perform files.tryRead(source)
    return match attempt with
        Ok(bytes) => match perform files.tryWrite(destination,bytes) with
            Ok(done) => Ok(size(bytes))
            Err(reason) => Err(reason)
        end
        Err(reason) => Err(reason)
    end
end
