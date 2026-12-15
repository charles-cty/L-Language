module Refined

signature fun next(input:Nat) => (result:Nat)
    requires input<=100
    ensures result>input
end

fun next(value:Nat) => (output:Nat)
    requires true
    ensures output==value+1
do
    return value+1
end
