module Application
import "arithmetic.l" as Arithmetic

signature fn main() returns (result:I64)
    ensures result==4
end

fn main() returns (value:I64) do
    return Arithmetic::next(3)
end
