signature READABLE do
    type Counter
    fun read(counter:Counter) => (result:Nat)
    effects {} end
end

signature COUNTER do
    include READABLE

    fun make(value:Nat) => (result:Counter)
        effects {} ensures read(result)==value
    end

    fun increment(counter:Counter) => (result:Counter)
        effects {} ensures read(result)==read(counter)+1
    end

    theorem roundtrip(value:Nat):
        read(make(value))==value
    end
end
