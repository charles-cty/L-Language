import "../stdlib/csv.l" as C

fn main() returns(result:Result[(Bytes,Bytes,Bytes),C::Error]) do
    // a,"b,c" followed by CRLF, then an empty field and "d""e".
    return C::inspect([97,44,34,98,44,99,34,13,10,44,34,100,34,34,101,34])
end
