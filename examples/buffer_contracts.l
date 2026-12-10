fn copy[n:Nat](input:Nat[n]) returns (result:Nat[n])
    ensures result==input
do
    buffer output:Nat capacity n do
        assert tryAppend(output,input)
        assert bufferLength(output)==n
        assert bufferLength(output)<=bufferCapacity(output)
        return bufferValues(output)
    end
end

fn main() returns (result:Nat[4])
    ensures result==[17,19,19,23]
do
    buffer output:Nat capacity 6 do
        assert tryAppend(output,[3,7,11,13])
        borrow bufferView(output) as prefix do
            borrow splitMutChecked(prefix,3) as (left,right) do
                borrow splitMutChecked(left,1) as (first,middle) do
                    assert independent(first,right)
                    fill(first,17)
                    fill(middle,19)
                    viewWrite(right,0,23)
                end
            end
        end
        return bufferValues(output)
    end
end
