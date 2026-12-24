fun main() => (r:Nat) do
  var i:Nat=0
  while i+9900<size(iota(10000)) do
    i:=i+1
  end
  return i
end
