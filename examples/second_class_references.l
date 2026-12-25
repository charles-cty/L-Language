record Pair do
    left:Nat,
    right:Nat
end

fun change(pair:borrow mut Pair) do
    pair.left:=pair.right+10
end

fun increment(value:borrow mut Nat) do
    value:=value+1
end

fun main() => (result:(Pair,Pair)) do
    var pair=Pair{left=3,right=7}
    let saved=pair
    change(pair)
    increment(pair.right)
    return (pair,saved)
end
