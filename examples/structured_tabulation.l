import "../stdlib/structured_grid.l" as Grid

fun main() => (result:Array[Grid::Cell,2,3])
    ensures result[1,2].coordinates==[1,2]
do
    return Grid::grid(tabulate([2,3],fun(index:(Nat,Nat))=>0))
end
