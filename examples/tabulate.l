fun main() => (r:Array[Nat,2,3]) do
    return tabulate([2,3],fun(index:(Nat,Nat))=>index.0*10+index.1)
end
