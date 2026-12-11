import "../stdlib/value_array_laws.l" as Values

theorem identity[n:Nat](points:Array[Values::Point,n]):
    map(fn(point:Values::Point)=>Values::Point{x=point.x,y=point.y},points)==points
proof
    show map(fn(point:Values::Point)=>Values::Point{x=point.x,y=point.y},points)==points
        by Values::rebuild(points)
end

record Sample do x:I64,y:I64 end

fn rebuild[n:Nat](points:Array[Sample,n]) returns(result:Array[Sample,n])
    ensures result==points
do
    return map(fn(point:Sample)=>Sample{y=point.y,x=point.x},points)
end

fn main() returns(result:Array[Sample,2])
    ensures result==[Sample{x=3,y=7},Sample{x=11,y=13}]
do
    return rebuild([Sample{x=3,y=7},Sample{x=11,y=13}])
end
