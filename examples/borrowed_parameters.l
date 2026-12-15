fun rewrite(left:borrow MutSlice[Nat],right:borrow MutSlice[Nat]) do
    fill(left,17)
    fill(right,19)
end

fun grow(output:borrow Buffer[Nat])
    requires bufferLength(output)<6
    ensures bufferValues(output)==concat(old(bufferValues(output)),[23])
do
    bufferReserve(output,6)
    assert tryAppend(output,[23])
end

fun main() => (result:Array[Nat,4]) do
    buffer output:Nat capacity 3 do
        assert tryAppend(output,[3,7,11])
        borrow splitMutChecked(output,1) as (left,right) do
            rewrite(left,right)
        end
        region work do
            grow(output)
        end
        return bufferValues(output)
    end
end
