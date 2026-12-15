record Box[A] do value:A end
type Option[A] = None | Some(A)

fun identity[A](value:A) => (result:A) do
    return value
end

fun boxed[A](value:A) => (result:Box[A]) do
    return Box{value=value}
end

fun first[A,n:Nat](values:Array[A,n]) => (result:A)
    requires n>0
do
    return values[0]
end

fun main() => (result:Box[Option[Nat]]) do
    let values:Array[Option[Nat],2]=[Some(7),None]
    return boxed(identity(first(values)))
end
