module ReshapeLaws

export theorem rowMajorSix(input:Array[Integer,6]):
    forall i in iota(2). forall j in iota(3).
        reshape([2,3],input)[i,j]==input[i*3+j]
proof
    show forall i in iota(2). forall j in iota(3).
        reshape([2,3],input)[i,j]==input[i*3+j] by arithmetic
end
