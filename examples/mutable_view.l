fun increase(view:borrow mut MutSlice[Nat]) do
    var i:Nat=0
    while i<viewLength(view) do
        view[i]:=view[i]+1
        i:=i+1
    end
end

fun main() => (result:(Array[Nat,3],Array[Nat,3])) do
    var values:Array[Nat,3]=[3,7,11]
    let saved=values
    borrow mutView(values) as view do
        increase(view)
    end
    return (values,saved)
end
