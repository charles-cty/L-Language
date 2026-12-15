fun main() => (r:Array[I64,3]) do
    var result:Array[I64,3]=[1,2,3]
    region work do
        let temporary=[5,6,7]
        result:=temporary
        borrow splitMut(result,1) as (left,right) do
            fill(left,0)
        end
    end
    return result
end
