fun truncate(b:borrow mut Buffer[Nat],length:Nat)
    requires length<=bufferLength(b)
    ensures bufferLength(b)==length
    ensures bufferCapacity(b)==old(bufferCapacity(b))
    ensures bufferValues(b)==take(length,old(bufferValues(b)))
do
    bufferTruncate(b,length)
end

fun main() => (result:(Array[Nat,3],Array[Nat,2],Nat))
    ensures result==([3,7,11],[19,23],4)
do
    buffer work:Nat capacity 4 do
        assert tryAppend(work,[3,7,11])
        let saved=bufferValues(work)
        truncate(work,0)
        assert tryAppend(work,[19,23])
        return (saved,bufferValues(work),bufferCapacity(work))
    end
end
