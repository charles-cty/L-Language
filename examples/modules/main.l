module Application
import "arithmetic.l" as Arithmetic

signature fun main() => (result:I64)
    ensures result==4
end

fun main() => (value:I64) do
    return Arithmetic::next(3)
end
