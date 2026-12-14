signature READABLE do
    type Counter
    total fn read(counter:Counter) returns (result:Nat)
    end
end

signature COUNTER do
    include READABLE

    total fn make(value:Nat) returns (result:Counter)
        ensures read(result)==value
    end

    total fn increment(counter:Counter) returns (result:Counter)
        ensures read(result)==read(counter)+1
    end

    theorem roundtrip(value:Nat):
        read(make(value))==value
    end
end
