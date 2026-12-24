fun main() => (r:Nat) do
  buffer b:Nat capacity 10000 do
    let ok=tryAppend(b,iota(10000))
    borrow bufferView(b) as v do
      var i:Nat=0
      while i<100 do
        viewWrite(v,i,i+1)
        i:=i+1
      end
      return v[99]
    end
  end
end
