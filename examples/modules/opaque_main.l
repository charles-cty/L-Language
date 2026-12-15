import "sealed.l" as S

fun main() => (result:Nat) do
    region scratch do
        let counter=S::make(19)
        let advanced=S::increment(counter)
        return S::read(advanced)
    end
end
