effect Service[Request,Response,Error] do
    query: Request -> Response resume tail_once
    stop: Error -> ! resume never
end

effect Marker do
    mark: () -> Nat resume tail_once
end

fun request[A,B,E,service:Service[A,B,E]](input:A) => (result:B)
    effects {service}
do
    return perform service.query(input)
end

fun main() => (result:(Nat,String)) do
    let count:Nat=handle marker:Marker in
        perform marker.mark()
    with
        return value=>value
        mark() resume k=>resume k(19)
    end
    let response:String=handle service:Service[Nat,String,Bytes] in
        request[service](count)
    with
        return value=>value
        stop(error)=>"stopped"
        query(input) resume k=>resume k("response")
    end
    return (count,response)
end
