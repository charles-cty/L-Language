module Arithmetic

signature fn next(value:I64) returns (result:I64)
    requires value>=0
    requires value<9223372036854775807
    ensures result==value+1
end

fn increment(value:I64) returns (result:I64) do
    return value+1
end

fn next(input:I64) returns (output:I64) do
    return increment(input)
end
