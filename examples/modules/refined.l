module Refined

signature fn next(input:Nat) returns (result:Nat)
    requires input<=100
    ensures result>input
end

fn next(value:Nat) returns (output:Nat)
    requires true
    ensures output==value+1
do
    return value+1
end
