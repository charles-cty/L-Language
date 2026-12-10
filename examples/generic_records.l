record Block[A,n:Nat] do
    data:Array[A,n],
    selected:Result[A,String]
end

type Option[A] = None | Some(A)

fn copy[n:Nat](block:Block[Option[I64],n])
    returns (result:Block[Option[I64],n])
    ensures result.data==block.data
do
    return block
end

fn main() returns (result:Block[Option[I64],2]) do
    region temporary do
        let block:Block[Option[I64],2]=Block{
            selected=Ok(Some(7)),
            data=[None,Some(3)]
        }
        return copy(block)
    end
end
