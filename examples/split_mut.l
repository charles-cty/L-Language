fun main() => (r: Array[I64,3]) do
    var a: Array[I64,3] = [5,6,7]
    let before = a
    borrow splitMut(a,1) as (left,right) do
        assert independent(left,right)
        fill(left,0)
    end
    assert before == [5,6,7]
    return a
end
