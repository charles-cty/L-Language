import "../stdlib/shape_lemmas.l" as Shapes

record Block[A,n:Nat] do values:Array[A,n] end

fn count[A,n:Nat](block:Block[A,n]) returns(result:Nat)
    ensures result==n
do
    have size(block.values)==n by Shapes::length(block.values)
    have forall i in iota(size(block.values)). i<n proof
        show forall i in iota(size(block.values)). i<n by Shapes::boundedPositions
    end
    return size(block.values)
end

fn main() returns(result:(Nat,Nat,Nat))
    ensures result==(3,2,0)
do
    let numeric:Block[Nat,3]=Block{values=[3,7,11]}
    let nested:Block[Nat[2],2]=Block{values=[[19,23],[29,31]]}
    let empty:Block[String,0]=Block{values=[]}
    have size(numeric.values)+size(empty.values)==3
        by Shapes::productLengths((numeric.values,empty.values))
    return (count(numeric),count(nested),count(empty))
end
