import "../stdlib/callback_rank.l" as Rank

fun main() => (result:(Array[Nat,2],Array[Nat,3]))
    ensures result.0==[10,10]
    ensures forall i in iota(3). result.1[i]==i*3+i+7
do
    let offset:Nat=7
    let row=fun(cell:Array[Nat,3])=>size(cell)+offset
    let pair=fun(left:Nat,right:Nat)=>left*3+right
    return (
        Rank::cells(reshape([2,3],iota(6)),row),
        Rank::paired(iota(3),iota(3)+offset,pair)
    )
end
