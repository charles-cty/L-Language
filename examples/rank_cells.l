fn rowDifference(row:I64[3]) returns (r:I64) do
    return row[2]-row[0]
end

fn main() returns (r:I64[2,3]) do
    let rows:I64[2,3]=reshape([2,3],[1,3,9,2,5,10])
    let differences=rank(rowDifference,1)(rows)
    return rank(add,(1,0))(rows,differences)
end
