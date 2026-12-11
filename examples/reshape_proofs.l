import "../stdlib/reshape_laws.l" as Reshape

theorem rowOrder(input:Integer[6]):
    forall i in iota(2). forall j in iota(3).
        reshape([2,3],input)[i,j]==input[i*3+j]
proof
    show forall i in iota(2). forall j in iota(3).
        reshape([2,3],input)[i,j]==input[i*3+j] by Reshape::rowMajorSix(input)
end

fn matrix(input:I64[6]) returns(result:I64[2,3])
    ensures forall i in iota(2). forall j in iota(3).
        result[i,j]==input[i*3+j]
do
    return reshape([2,3],input)
end

fn main() returns(result:I64[3,2])
    ensures result[2,1]==19
do
    return transpose(matrix([3,7,11,13,17,19]))
end
