import "../stdlib/structured_grid.l" as Grid

fn main() returns(result:Array[Grid::Cell,2,3])
    ensures result[1,2].coordinates==[1,2]
do
    return Grid::grid(tabulate([2,3],fn(index:(Nat,Nat))=>0))
end
