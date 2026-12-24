# Stackless tasks and delayed resumption

[Async](../stdlib/async.l) schedules a fixed array of jobs. Each job receives a
fresh instance of the `Async[A]` effect. It returns an ordinary value of type
`A`. Helpers can forward the instance or call an effect-polymorphic callback.
The scheduler handles the local requests and propagates the other effects in
the callback row.

Run [the example](../examples/async.l) from the repository root.

```sh
dune exec lc -- run examples/async.l
dune exec lc -- build examples/async.l --sanitize -o _build/async
_build/async
```

Both commands that run the program print
`[Async::Ready(42),Async::Ready(41),Async::Ready(7)]`. Job 0 waits for job 1,
which yields twice and returns 41. Job 2 yields once and returns 7.

## Effect-polymorphic calls

The same helper can run a pure callback or a callback that suspends a job.
The compiler infers the effect row `r` at each call. Only the job needs the
scoped instance `a`.

```text
fun through[A,r:Effect](f:fn()->A effects {|r}) => (out:A) effects {|r} do
    return f()
end
```

Inside a job, `through(fun()=>Async::await[a](1))` returns a `Future`.
The call to `through` suspends with its caller and returns when the
scheduler supplies the response. A call such as `through(fun()=>true)`
returns a Boolean immediately. The helper has no dependency on Async.

## Scheduling

* `Async::runAll(jobs)` requires a [copyable](affine-values.md) result type
  `A:Copy` because several jobs can await the same result. It starts jobs in array order. Their zero-based indices
  identify the tasks. The output preserves that order.
* `Async::yield[a]()` puts the current job at the back of the queue.
* `Async::await[a](id)` waits for a submitted job. It returns `Ready(value)`
  when the job completes and `Pending` for an out-of-range index.
* The scheduler skips blocked jobs. If a complete pass finds no runnable
  job, it leaves the blocked results at `Pending` and releases their frames.
  A self-wait or a cycle can cause this exit.

Execution is cooperative. A task that never yields or returns can prevent
other jobs from running. Host file operations still run synchronously.
The library provides no timers, event loop for external I/O, or parallel
execution. The scheduler declares `div` and `trap` in addition to the
ambient row. Time and allocation budgets apply across all turns.

## A continuation without a scheduler

```text
fun main() => (r:Nat) do
    store ready:affine fn(Nat)->Nat do
        let first=handle a:Reader[Nat] in perform a.get()+1 with
            return x=>x
            get(k)=>do storePush(ready,k) return 0 end
        end
        let saved=storeTake(ready,0)
        return first+saved(41)
    end
end
```

The clause returns 0 to the initial caller. The store publishes the transfer
when the clause returns. A later `saved(41)` supplies 41 at the request
site, runs the addition and the return clause, and returns 42 to the resumer.
The restored handler can receive another request and transfer a new continuation.

The [generic queue](../stdlib/queue.l) accepts the function directly.
It can also store a closure such as `fun()=>k(41)` in a store of type
`Store[affine fn()->Nat]`. The scheduler uses
`affine fn(Future[A])->Step[A] effects {|r}` to keep the ambient row.

`affine fn(Response)->Answer` has one owner. Passing it by value consumes
the source binding on that path. The final clause binder can be any fresh
name. A removed token can be resumed, dropped with `drop(saved)`, or returned
to its original store. The store releases its queued and unused removed
tokens on exit. See [regions](regions.md) for storage rules.

## Lifetime and verification

The compiler records ambient effect identities on the continuation. The
store must be in scope at handler installation. Captured effect instances and
capabilities must outlive it. The movable activation owns its local allocations
and copies immutable inputs. It cannot capture an outer mutable location, an
external storage borrow, or a second continuation. The store owner can resume
after exclusive borrows end.

A handler that transfers a continuation requires a direct tail call for
each immediate resumption. Local handlers that keep their continuations can use
non-tail resumption. Transfer requires a stateless handler with no response
predicate, handler invariant, or answer predicate. A borrowed request still
requires immediate tail resumption.

The verifier checks a deferred suffix with a fresh response and forgets mutable
state across scheduler turns. It treats the result of an indirect call as unknown.
Queue order, progress, and absence of deadlock have no automatic proof rule.
[Regression tests](../tests/async.ml) compare interpreter and native results,
check ownership errors, and run 500,000 yields. The native stress test limits
the stack to 2 MiB and the address space to 64 MiB. Each operation clause
reclaims its request and temporary answer storage when it finishes.
