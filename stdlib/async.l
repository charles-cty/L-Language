module Async
import "queue.l" as Queue

// A task number is its position in the input array. A pending task owns
// exactly one continuation until the scheduler resumes it or the scope exits.
export type Future[A] = Pending | Ready(A)
type Wait = Yield | Await(Nat)
type Step[A] = Done((Nat,A)) | Parked(Wait)

export effect Async[A] do
    yield: () -> Future[A]
    await: Nat -> Future[A]
end

signature fun yield[A,a:Async[A]]() effects {a} end
fun yield[A,a:Async[A]]() effects {a} do
    let ignored=perform a.yield()
end

signature fun await[A,a:Async[A]](id:Nat) => (r:Future[A]) effects {a} end
fun await[A,a:Async[A]](id:Nat) => (r:Future[A]) effects {a} do
    return perform a.await(id)
end

// Schedule the first runnable task in submission order. Move blocked tasks
// to the back. A full pass with no progress cancels the remaining tasks.
signature fun runAll[A:Copy,n:Nat,r:Effect](jobs:Array[fn(Async[A])->A effects {|r},n])
    => (out:Array[Future[A],n]) effects {div,trap|r}
end
fun runAll[A:Copy,n:Nat,r:Effect](jobs:Array[fn(Async[A])->A effects {|r},n])
    => (out:Array[Future[A],n]) effects {div,trap|r}
do
    let empty:Future[A]=Pending
    var results=tabulate([n],fun(i:Nat)=>empty)
    store waits:Wait do
        store ready:affine fn(Future[A])->Step[A] effects {|r} do
            var i:Nat=0
            while i<n do
                let id=i
                let job=jobs[id]
                let step:Step[A]=handle a:Async[A] in job(a) with
                    return x=>Done((id,x))
                    yield(k)=>do Queue::push(ready,k) return Parked(Yield) end
                    await(target,k)=>do Queue::push(ready,k) return Parked(Await(target)) end
                end
                match step with
                    Done(pair)=>do results:=update(results,pair.0,Ready(pair.1)) end
                    Parked(reason)=>Queue::push(waits,reason)
                end
                i:=i+1
            end
            var count=storeSize(ready)
            var blocked:Nat=0
            while blocked<count do
                let k=Queue::pop(ready)
                let reason=Queue::pop(waits)
                let value:Future[A]=match reason with
                    Yield=>Pending
                    Await(target)=>if target<n then results[target] else Pending end
                end
                let runnable=match reason with
                    Yield=>true
                    Await(target)=>target>=n or match value with Ready(x)=>true Pending=>false end
                end
                if runnable then
                    let step=k(value)
                    match step with
                        Done(pair)=>do results:=update(results,pair.0,Ready(pair.1)) end
                        Parked(next)=>Queue::push(waits,next)
                    end
                    blocked:=0
                else
                    Queue::push(ready,k)
                    Queue::push(waits,reason)
                    blocked:=blocked+1
                end
                count:=storeSize(ready)
            end
            return results
        end
    end
end
