import "../stdlib/async.l" as Async

fun main() => (r:Array[Async::Future[Nat],3]) do
    return Async::runAll([
        fun(a)=>do
            let input=Async::await[a](1)
            return match input with Async::Ready(x)=>x+1 Async::Pending=>0 end
        end,
        fun(a)=>do
            Async::yield[a]()
            Async::yield[a]()
            return 41
        end,
        fun(a)=>do
            Async::yield[a]()
            return 7
        end
    ])
end
