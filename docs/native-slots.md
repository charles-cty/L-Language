# Native value slots

The C backend assigns non-overlapping live `LValue` locals to shared stack
slots. This permits larger source functions within the existing compiler frame
limit. It leaves heap arrays, buffer storage, arena allocation, source operand
order, runtime ticks, and required guards unchanged.

This pass applies to the direct C emission path. Programs using the explicit
control machine bypass stack-slot allocation and store locals in typed heap
activation records instead. Calls, general resumptions, and separately compiled
modules use that machine; see [the CBPV core](cbpv.md) and
[effect execution](effect-rows.md).

[native_slots.ml](../lib/native_slots.ml) runs after statement-AST lowering and
before C emission. It builds a control-flow graph for declarations,
assignments, conditions, loops, breaks, returns, labels, and jumps. Fixed-point
backward liveness includes loop backedges and abortive-handler jumps. An
interference graph records simultaneously live values and definitions that
must survive on an outgoing edge. Deterministic greedy coloring assigns stack
slots. A consistency check rejects conflicting assignments before emission.

Parameters retain their existing storage. Every local whose address is taken
also retains separate C storage. This includes source bindings referenced by
tail-resuming handler descriptors. Their addresses can remain observable after
the expression that created a descriptor. `LArena`, handler tables, reference
arrays, and non-`LValue` loop counters keep their own declarations. Source and
compiler-local names remain unique under the lowering's binding rules.

Only local scalar descriptors share slots. Values are passed by value and
their payload storage stays in its existing destination arena. A slot can be
the target of an assignment whose right-hand side reads its previous value;
C evaluates that right-hand side before storing the result. Addressed locals
are excluded from this case. The pass changes no operation or operand order.
Native terminal cleanup and the handler pending-payload protocol retain their
existing paths.

Generated functions use the GCC/Clang `noinline` attribute. This retains a C
function boundary for each frame checked by the compiler and counted by the
runtime. The current Linux/POSIX native backend requires a C11 compiler with
that attribute and its existing frame-warning options. The 8 KiB compiler
frame limit, generated call-depth limit, copy-depth limit, and startup stack
envelope remain enabled. A function can still exceed the frame limit because
of many simultaneously live values, descriptors, or ABI temporaries.

This pass is trusted compiler code. It is independent of the Souffle source
resource projection. The allocation supplies no permission to reuse source
buffers or remove a guard. Lean/Rocq semantic preservation remains deferred.

[native_slots.ml](../tests/native_slots.ml) compares allocated and unallocated
native statement programs with separate numeric models. Cases distinguish
multiple live operands, loop-carried state, forward/backward labels, nested
breaks, joins, and address-taken locals whose aliases remain live. A longer
source block checks bounded stack use and its result. The complete source
suite also exercises nested effects, captures, region cleanup, recursion,
shape guards, arrays, and file errors through the selected native execution path.
Native tests use ASan and UBSan. The [CSV application](csv.md) supplies the larger function
case that required this allocation path.
