fun main() => (r:Nat) do
  buffer b:Nat capacity 10100 do
    let ok=tryAppend(b,iota(10000))
    var i:Nat=0
    while i<100 do
      i:=i+1
      bufferReserve(b,10000+i)
    end
    return bufferCapacity(b)+bufferLength(b)
  end
end
