import "choice.l" as C

fun main() => (result:(Nat,C::Selection,C::Selection)) do
    region work do
        let selection=C::make(19)
        return (C::read(selection),selection,C::empty())
    end
end
