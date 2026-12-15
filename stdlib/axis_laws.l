module AxisLaws

export theorem cycleInverse[a:Nat,b:Nat,c:Nat](input:Array[Integer,a,b,c]):
    permuteAxes([2,0,1],permuteAxes([1,2,0],input))==input
proof
    show permuteAxes([2,0,1],permuteAxes([1,2,0],input))==input by arithmetic
end

export theorem transposeOrder[a:Nat,b:Nat,c:Nat](input:Array[Integer,a,b,c]):
    transpose(input)==permuteAxes([2,1,0],input)
proof
    show transpose(input)==permuteAxes([2,1,0],input) by arithmetic
end
