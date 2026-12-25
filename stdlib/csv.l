module Csv

export opaque record Table do data:Bytes,fieldEnds:Bytes,rowEnds:Bytes end
export type Error = UnexpectedQuote(Nat) | UnclosedQuote(Nat)
                  | MissingSeparator(Nat) | BareCarriageReturn(Nat) | InvalidByte(Nat)

signature fun parse(input:Bytes) => (result:Result[Table,Error]) effects {} end
signature fun layout(table:Table) => (result:(Bytes,Bytes,Bytes)) effects {} end
signature fun inspect(input:Bytes) => (result:Result[(Bytes,Bytes,Bytes),Error]) effects {} end
signature fun encode(table:Table,limit:Nat) => (result:Result[Bytes,Nat]) effects {} end

// Actions: 0/1 append bare/quoted, 2/3 open/close quote, 4/5 end field/row,
// and 6/7 unexpected quote/missing separator.
fun classify(state:Nat,byte:Nat) => (result:Nat) effects {} do
    if state==2 then
        return if byte==34 then 3 else 1 end
    end
    if state==3 and byte==34 then return 1 end
    if byte==44 then return 4 end
    if byte==10 or byte==13 then return 5 end
    if state==3 then return 7 end
    if byte==34 then
        return if state==0 then 2 else 6 end
    end
    return 0
end

fun publish(data:borrow mut Buffer[Nat],fields:borrow mut Buffer[Nat],rows:borrow mut Buffer[Nat])
    => (result:Table)
effects {} do
    return Table{data=bufferValues(data),fieldEnds=bufferValues(fields),rowEnds=bufferValues(rows)}
end

fun scan[errors:Fail[Error]](input:Bytes) => (result:Table) effects {errors} do
    let n=size(input)
    buffer data:Nat capacity n do
        buffer fields:Nat capacity n+1 do
            buffer rows:Nat capacity n+1 do
                var i:Nat=0
                // States: field start, unquoted field, quoted field, closing quote.
                var state:Nat=0
                var opening:Nat=0
                var rowOpen:Bool=false
                while i<n
                    invariant i<=n
                    invariant bufferLength(data)<=i
                    invariant bufferLength(fields)<=i
                    invariant bufferLength(rows)<=i
                    invariant bufferCapacity(data)==n
                    invariant bufferCapacity(fields)==n+1
                    invariant bufferCapacity(rows)==n+1
                    decreases n-i
                do
                    let byte=input[i]
                    if byte>255 then perform errors.fail(InvalidByte(i)) end
                    let action=classify(state,byte)
                    if action==6 then perform errors.fail(UnexpectedQuote(i)) end
                    if action==7 then perform errors.fail(MissingSeparator(i)) end
                    if action==0 or action==1 then
                        assert tryAppend(data,[byte])
                        state:=if action==0 then 1 else 2 end
                    end
                    if action==2 then state:=2 opening:=i end
                    if action==3 then state:=3 end
                    if action==5 and byte==13 then
                        if i+1>=n then perform errors.fail(BareCarriageReturn(i)) end
                        if input[i+1]!=10 then perform errors.fail(BareCarriageReturn(i)) end
                        i:=i+1
                    end
                    if action==4 or action==5 then
                        assert tryAppend(fields,[bufferLength(data)])
                        state:=0
                    end
                    if action==5 then
                        assert tryAppend(rows,[bufferLength(fields)])
                    end
                    rowOpen:=action!=5
                    i:=i+1
                end
                if state==2 then perform errors.fail(UnclosedQuote(opening)) end
                if rowOpen then
                    assert tryAppend(fields,[bufferLength(data)])
                    assert tryAppend(rows,[bufferLength(fields)])
                end
                return publish(data,fields,rows)
            end
        end
    end
end

fun parse(input:Bytes) => (result:Result[Table,Error]) effects {} do
    return handle errors:Fail[Error] in
        Ok(scan[errors](input))
    with
        return value=>value
        fail(error)=>Err(error)
    end
end

fun layout(table:Table) => (result:(Bytes,Bytes,Bytes)) effects {} do
    return (table.data,table.fieldEnds,table.rowEnds)
end

fun inspect(input:Bytes) => (result:Result[(Bytes,Bytes,Bytes),Error]) effects {} do
    return match parse(input) with
        Ok(table)=>Ok(layout(table))
        Err(error)=>Err(error)
    end
end

fun encodeField(table:Table,field:Nat,begin:Nat,first:Bool,output:borrow mut Buffer[Nat])
    => (result:Result[Nat,Nat])
    effects {} requires field<size(table.fieldEnds)
do
    if not first then
        if not tryAppend(output,[44]) then return Err(bufferLength(output)+1) end
    end
    if not tryAppend(output,[34]) then return Err(bufferLength(output)+1) end
    let finish=min(table.fieldEnds[field],size(table.data))
    var cursor:Nat=begin
    while cursor<finish
        decreases finish-min(cursor,finish)
    do
        let byte=table.data[cursor]
        if byte==34 then
            if not tryAppend(output,[34,34]) then return Err(bufferLength(output)+2) end
        else
            if not tryAppend(output,[byte]) then return Err(bufferLength(output)+1) end
        end
        cursor:=cursor+1
    end
    if not tryAppend(output,[34]) then return Err(bufferLength(output)+1) end
    return Ok(finish)
end

fun encode(table:Table,limit:Nat) => (result:Result[Bytes,Nat]) effects {} do
    buffer output:Nat capacity limit do
        var row:Nat=0
        var field:Nat=0
        var begin:Nat=0
        while row<size(table.rowEnds)
            decreases size(table.rowEnds)-min(row,size(table.rowEnds))
        do
            let last=min(table.rowEnds[row],size(table.fieldEnds))
            var first:Bool=true
            while field<last
                invariant row<size(table.rowEnds)
                decreases last-min(field,last)
            do
                let outcome=match encodeField(table,field,begin,first,output) with
                    Ok(next)=>(true,next)
                    Err(required)=>(false,required)
                end
                if not outcome.0 then return Err(outcome.1) end
                begin:=outcome.1
                first:=false
                field:=field+1
            end
            if not tryAppend(output,[13,10]) then return Err(bufferLength(output)+2) end
            row:=row+1
        end
        return Ok(bufferValues(output))
    end
end
