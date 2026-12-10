import "sealed.l" as S

fn main() returns(result:Nat) do
    region scratch do
        let counter=S::make(19)
        let advanced=S::increment(counter)
        return S::read(advanced)
    end
end
