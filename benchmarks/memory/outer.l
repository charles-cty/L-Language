fun main() => (r:Nat) do
  var i:Nat=0
  var count:Nat=0
  var latest=iota(10000)
  while i<100 do
    let v=iota(10000)
    latest:=v
    count:=count+size(v)
    i:=i+1
  end
  return count+size(latest)
end
