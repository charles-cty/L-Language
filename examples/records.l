record Packet[n:Nat] do
    data:Nat[n],
    origin:I64
end

fn copy[n:Nat](packet:Packet[n]) returns (result:Packet[n])
    ensures result.data==packet.data
    ensures result.origin==packet.origin
do
    return packet
end

fn main() returns (result:Packet[3]) do
    region temporary do
        let packet:Packet[3]=Packet{origin=7,data=[3,7,11]}
        return copy(packet)
    end
end
