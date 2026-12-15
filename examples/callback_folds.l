import "../stdlib/callback_folds.l" as Folds

fun main() => (result:(Nat,Nat,Array[Nat,3]))
    ensures result==(19,19,[0,7,19])
do
    let offset:Nat=1
    let left=fun(acc:Nat,item:Nat)=>if acc==0 then item+4 else item+7+offset end
    let right=fun(item:Nat,acc:Nat)=>if acc==0 then item-4 else item+15+offset end
    return (Folds::left(left),Folds::right(right),Folds::prefixes(left))
end
