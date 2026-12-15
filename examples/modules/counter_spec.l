signature READABLE do
    type Counter
    total fun read(counter:Counter) => (result:Nat)
    end
end

signature COUNTER do
    include READABLE

    total fun make(value:Nat) => (result:Counter)
        ensures read(result)==value
    end

    total fun increment(counter:Counter) => (result:Counter)
        ensures read(result)==read(counter)+1
    end

    theorem roundtrip(value:Nat):
        read(make(value))==value
    end
end
