fun main() => (r:Array[I64,3]) do
    buffer output:I64 capacity 2 do
        assert tryAppend(output,[3,7])
        assert not tryAppend(output,[11])
        region work do
            bufferReserve(output,4)
            assert tryAppend(output,[11])
        end
        return bufferValues(output)
    end
end
