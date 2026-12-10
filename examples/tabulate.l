fn main() returns (r:Nat[2,3]) do
    return tabulate([2,3],fn(index:(Nat,Nat))=>index.0*10+index.1)
end
