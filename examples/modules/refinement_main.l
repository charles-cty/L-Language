import "refined.l" as R

fun main() => (result:Nat)
    ensures result>7
do
    return R::next(7)
end
