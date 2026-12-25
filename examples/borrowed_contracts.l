fun appendOne(output:borrow mut Buffer[Nat],value:Nat)
    requires bufferLength(output)<bufferCapacity(output)
    ensures bufferValues(output)==concat(old(bufferValues(output)),[value])
    ensures bufferCapacity(output)==old(bufferCapacity(output))
do
    assert tryAppend(output,[value])
end

fun put(view:borrow mut MutSlice[Nat],index:Nat,value:Nat)
    requires index<viewLength(view)
    ensures values(view)==update(old(values(view)),index,value)
do
    viewWrite(view,index,value)
end

fun main() => (result:Array[Nat,4])
    ensures result==[3,17,11,23]
do
    buffer output:Nat capacity 4 do
        assert tryAppend(output,[3,7,11])
        borrow splitMutChecked(output,1) as (left,right) do
            put(right,0,17)
            assert values(left)==[3]
        end
        appendOne(output,23)
        return bufferValues(output)
    end
end
