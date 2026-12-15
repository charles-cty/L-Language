module Arithmetic

signature fun next(value:I64) => (result:I64)
    requires value>=0
    requires value<9223372036854775807
    ensures result==value+1
end

fun increment(value:I64) => (result:I64) do
    return value+1
end

fun next(input:I64) => (output:I64) do
    return increment(input)
end
