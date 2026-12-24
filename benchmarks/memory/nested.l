fun main() => (r:Nat) do
  let row=iota(10000)
  var rows=[row,row]
  var i:Nat=0
  while i<100 do
    rows:=update(rows,0,update(rows[0],i,i+1))
    i:=i+1
  end
  return rows[0][99]+rows[1][99]
end
