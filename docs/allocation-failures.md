# Native allocation and cleanup fault tests

The implementation plan requires failures between acquisition, construction,
publication, and release to exercise the cleanup paths. Logical element-budget
tests cover source allocation policy. Physical allocation tests also cover
allocation records, backing storage, shape metadata, and uncharged copies into
the caller's result arena.

[allocation_faults.ml](../tests/allocation_faults.ml) compiles admitted source
through the ordinary lowering, native slot pass, C emitter, and C11 compiler.
The test links [allocation_tracker.c](../tests/allocation_tracker.c) with GNU
linker wrappers for `malloc`, `calloc`, `free`, `fopen`, and `fclose`. These
wrappers belong to the test executable. Production builds use their ordinary
allocator and I/O operations.

## Failure paths

Each source case first executes without an injected failure. The test compares
its result or terminal error with an explicit expected outcome and the reference
interpreter. The tracker counts allocation attempts on that path. A new process
then fails each allocation ordinal, from the first through the last observed
attempt. Each failed run must:

- reach exactly the requested allocation ordinal;
- report the corresponding metadata or data allocation error with exit code 2;
- produce no source result;
- release every tracked allocation and close every acquired file exactly once;
- perform no further wrapped allocation after the injected failure.

The first ordinal beyond the observed path must preserve the original result
or terminal error. This checks both sides of the failure boundary without a
fixed allocation-count expectation. The tests run with ASan and UBSan.

The [source example](../examples/allocation_safety.l) supplies nested record,
sum, Result, and array construction; immutable closure capture and return;
buffer reserve, append, and nested views; rank cells; a partially initialized
tabulation that fails on its third element; and an abortive Fail payload copied
across function, region, and borrow boundaries. File cases use binary input and
output, including NUL and byte 255.
The example also proves the buffer capacity premises, the abortive exit's
payload and buffer-state contract, and the caller's payload assertion. Its
always-abortive helper establishes `ensures false` for the normal exit, so
callers do not need a spurious normal-return path.

## File errors and test controls

A separate fault reports a close error after the underlying `fclose` has run.
This models a release operation that consumes ownership and reports failure.
Recoverable interfaces must return `Err("IoError")`; the terminal interface
must report `IoError`. The tests sweep every allocation on these error paths
as well, including allocation of the error payload after the file has closed.
Completed writes remain observable when close reports an error.

Coverage checks require both allocation-record and backing-storage failures
while a file is open, an allocation failure after a close error, and failures
while earlier allocations remain live. Fixed tracking tables and existing
exit registration let the tracker check cleanup without a new tracked
allocation. Each child receives its own fault settings.

[allocation_tracker_probe.c](../tests/allocation_tracker_probe.c) independently
checks the tracker. Normal allocation/free and injected failure paths pass.
Intentional leaks, double frees, open files, double closes, and allocation after
failure must be detected. The negative controls verify that exit alone cannot
satisfy the cleanup checks.

Run these cases with `dune runtest`. The harness requires the Linux C toolchain,
GNU linker wrapping, and sanitizer support already used by native tests. It
observes allocation and file calls from the generated translation unit; private
allocations inside libc and the sanitizer remain outside the tracker. Fixed
tables bound test workloads. The tests establish these concrete paths and
failure boundaries. The general memory-safety invariant and compiler
preservation arguments remain separate requirements.
