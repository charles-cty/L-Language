import "../stdlib/reversal.l" as Reversal

fn main() returns(result:(I64[3],Nat))
    ensures result==([11,7,3],0)
do
    let values:I64[3]=[3,7,11]
    have take(2,reverse(values))==reverse(drop(1,values))
        by Reversal::prefix(values,2)
    let empty:String[0]=[]
    have size(reverse(empty))==0 by Reversal::length(empty)
    return (Reversal::reversed(values),size(reverse(empty)))
end
