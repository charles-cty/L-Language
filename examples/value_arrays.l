record Point do x:Nat,y:Nat end
type Option[A] = None | Some(A)

fn main() returns (result:Array[Option[Point],3]) do
    region temporary do
        let points:Array[Point,3]=tabulate([3],fn(i:Nat)=>Point{x=i,y=7})
        return map(fn(point:Point)=>Some(point),points)
    end
end
