fun double[n:Nat](input:Array[Nat,n]) => (result:Array[Nat,n])
    ensures result==input+input
do
    return 2*input
end

fun nonnegative[n:Nat](input:Array[I64,n],index:Nat) => (result:I64)
    requires index<n
    requires forall i in iota(n). input[i]>=0
    ensures result>=0
do
    return input[index]
end

fun clear(view:borrow mut MutSlice[Nat])
    ensures forall i in iota(viewLength(view)). view[i]==0
do
    fill(view,0)
end

fun main() => (result:Array[Nat,3])
    ensures forall i in iota(3). result[i]==0
do
    buffer output:Nat capacity 3 do
        assert tryAppend(output,[3,7,11])
        borrow bufferView(output) as view do
            clear(view)
        end
        return bufferValues(output)
    end
end
