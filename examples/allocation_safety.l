record Batch do
    rows:Array[Array[Nat,3],2],
    label:String
end

type Envelope[A] = Empty | Data(A)

fun nestedResult() => (result:Envelope[Batch]) do
    region construction do
        return Data(Batch{
            rows=tabulate([2],fun(i:Nat)=>[i,i+1,i+2]),
            label="rows"
        })
    end
end

fun makeClosure() => (result:fn() -> Array[Nat,3]) do
    region captures do
        let seed:Array[Nat,3]=[3,7,11]
        return fun()=>seed
    end
end

fun bufferGrowth() => (result:Array[Nat,3]) do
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

fun stop[errors:Fail[Array[Nat,2]]](output:borrow mut Buffer[Nat])
    => (result:Array[Nat,2]) effects {errors}
    requires bufferLength(output)==0
    requires bufferCapacity(output)>=3
    ensures false
    on errors.fail(payload) ensures payload==[7,11] and bufferValues(output)==[17,7,11]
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

fun failurePromotion() => (result:Array[Nat,3]) do
    buffer output:Nat capacity 3 do
        let payload=handle errors:Fail[Array[Nat,2]] in
            stop[errors](output)
        with
            return value=>value
            fail(value)=>value
        end
        assert payload==[7,11]
        return bufferValues(output)
    end
end

fun partialConstruction() => (result:Array[Result[Array[Nat,3],String],4]) do
    return tabulate([4],fun(i:Nat)=>Ok([i,if i==2 then 1/0 else 7 end,11]))
end

fun rankCells() => (result:Array[I64,2,3]) do
    return rank(fun(a,b)=>a+b,(1,0))(reshape([2,3],[3,7,11,13,17,19]),[2,5])
end

fun readFile(path:String) => (result:Result[Bytes,String]) effects {files,div,trap} do
    return perform files.tryRead(path)
end

fun readTerminal(path:String) => (result:Bytes) effects {files,div,trap} do
    return perform files.read(path)
end

fun writeFile(path:String) => (result:Result[(),String]) effects {files,div,trap} do
    return perform files.tryWrite(path,[65,0,255,10])
end

fun main() => (result:Array[Nat,3]) do
    let restored=makeClosure()
    return restored()
end
