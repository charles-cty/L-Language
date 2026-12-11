record Batch do
    rows:Array[Nat[3],2],
    label:String
end

type Envelope[A] = Empty | Data(A)

fn nestedResult() returns(result:Envelope[Batch]) do
    region construction do
        return Data(Batch{
            rows=tabulate([2],fn(i:Nat)=>[i,i+1,i+2]),
            label="rows"
        })
    end
end

fn makeClosure() returns(result:() -> Nat[3]) do
    region captures do
        let seed:Nat[3]=[3,7,11]
        return fn()=>seed
    end
end

fn bufferGrowth() returns(result:Nat[3]) do
    buffer output:Nat capacity 1 do
        assert tryAppend(output,[3])
        bufferReserve(output,4)
        assert tryAppend(output,[7,11])
        borrow bufferView(output) as prefix do
            borrow splitMutChecked(prefix,1) as (left,right) do
                fill(left,17)
                viewWrite(right,1,19)
            end
        end
        return bufferValues(output)
    end
end

fn stop[errors:Fail[Nat[2]]](output:borrow Buffer[Nat])
    returns(result:Nat[2]) effects {errors}
    requires bufferLength(output)==0
    requires bufferCapacity(output)>=3
    ensures false
    fails payload:Nat[2] ensures payload==[7,11] and bufferValues(output)==[17,7,11]
do
    region payload do
        assert tryAppend(output,[3,7,11])
        borrow bufferView(output) as prefix do
            borrow splitMutChecked(prefix,1) as (left,right) do
                fill(left,17)
                return perform errors.fail(values(right))
            end
        end
    end
end

fn failurePromotion() returns(result:Nat[3]) do
    buffer output:Nat capacity 3 do
        let payload=handle errors:Fail[Nat[2]] in
            stop[errors](output)
        with
            return value=>value
            fail(value)=>value
        end
        assert payload==[7,11]
        return bufferValues(output)
    end
end

fn partialConstruction() returns(result:Array[Result[Nat[3],String],4]) do
    return tabulate([4],fn(i:Nat)=>Ok([i,if i==2 then 1/0 else 7 end,11]))
end

fn rankCells() returns(result:I64[2,3]) do
    return rank(add,(1,0))(reshape([2,3],[3,7,11,13,17,19]),[2,5])
end

fn readFile(path:String) returns(result:Result[Bytes,String]) effects {files} do
    return perform files.tryRead(path)
end

fn readTerminal(path:String) returns(result:Bytes) effects {files} do
    return perform files.read(path)
end

fn writeFile(path:String) returns(result:Result[Unit,String]) effects {files} do
    return perform files.tryWrite(path,[65,0,255,10])
end

fn main() returns(result:Nat[3]) do
    let restored=makeClosure()
    return restored()
end
