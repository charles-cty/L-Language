module ValueArrayLaws

export record Point do x:Integer,y:Integer end

export theorem rebuild[n:Nat](points:Array[Point,n]):
    map(fun(point:Point)=>Point{y=point.y,x=point.x},points)==points
proof
    show map(fun(point:Point)=>Point{y=point.y,x=point.x},points)==points by arithmetic
end

export theorem compose[n:Nat](points:Array[Point,n]):
    map(fun(point:Point)=>Point{x=point.x*2,y=point.y},
        map(fun(point:Point)=>Point{x=point.x+3,y=point.y},points))
    ==map(fun(point:Point)=>Point{x=(point.x+3)*2,y=point.y},points)
proof
    show map(fun(point:Point)=>Point{x=point.x*2,y=point.y},
        map(fun(point:Point)=>Point{x=point.x+3,y=point.y},points))
        ==map(fun(point:Point)=>Point{x=(point.x+3)*2,y=point.y},points) by arithmetic
end
