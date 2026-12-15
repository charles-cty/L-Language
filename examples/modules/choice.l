module Choice

record Payload do value:Nat end
export opaque type Selection = Empty | Selected(Payload)

signature fun empty() => (result:Selection) end
signature fun make(value:Nat) => (result:Selection) end
signature fun read(selection:Selection) => (result:Nat) end

fun empty() => (result:Selection) do
    return Empty
end

fun make(value:Nat) => (result:Selection) do
    return Selected(Payload{value=value})
end

fun read(selection:Selection) => (result:Nat) do
    return match selection with
        Empty=>0
        Selected(payload)=>payload.value
    end
end
