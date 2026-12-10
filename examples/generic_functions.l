record Box[A] do value:A end
type Option[A] = None | Some(A)

fn identity[A](value:A) returns (result:A) do
    return value
end

fn boxed[A](value:A) returns (result:Box[A]) do
    return Box{value=value}
end

fn first[A,n:Nat](values:Array[A,n]) returns (result:A)
    requires n>0
do
    return values[0]
end

fn main() returns (result:Box[Option[Nat]]) do
    let values:Array[Option[Nat],2]=[Some(7),None]
    return boxed(identity(first(values)))
end
