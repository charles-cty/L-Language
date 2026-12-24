fun main() => (r:Nat) do
  var a=iota(10000)
  var i:Nat=0
  while i<100 do
    a:=update(a,i,i+1)
    i:=i+1
  end
  return a[99]
end
