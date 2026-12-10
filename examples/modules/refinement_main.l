import "refined.l" as R

fn main() returns (result:Nat)
    ensures result>7
do
    return R::next(7)
end
