fun main() => (r:Nat) do
  var i:Nat=0
  while i<101 do
    let limit=size(iota(10000))
    if i+9900>=limit then return i end
    i:=i+1
  end
  return i
end
