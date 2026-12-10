fn double[n:Nat](input:Nat[n]) returns (result:Nat[n])
    ensures result==input+input
do
    return 2*input
end

fn nonnegative[n:Nat](input:I64[n],index:Nat) returns (result:I64)
    requires index<n
    requires forall i in iota(n). input[i]>=0
    ensures result>=0
do
    return input[index]
end

fn clear(view:borrow MutSlice[Nat])
    ensures forall i in iota(viewLength(view)). view[i]==0
do
    fill(view,0)
end

fn main() returns (result:Nat[3])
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
