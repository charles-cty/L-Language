module Choice

record Payload do value:Nat end
export opaque type Selection = Empty | Selected(Payload)

signature fn empty() returns(result:Selection) end
signature fn make(value:Nat) returns(result:Selection) end
signature fn read(selection:Selection) returns(result:Nat) end

fn empty() returns(result:Selection) do
    return Empty
end

fn make(value:Nat) returns(result:Selection) do
    return Selected(Payload{value=value})
end

fn read(selection:Selection) returns(result:Nat) do
    return match selection with
        Empty=>0
        Selected(payload)=>payload.value
    end
end
