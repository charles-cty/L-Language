# Native memory comparison

Run `bash benchmarks/memory/run.sh` at the checkout root on Linux. The
script requires GNU time, prlimit, a C11 compiler, and GNU linker wrapping.
Set `LC_EXE` to select an existing compiler. The script compares each native
result with the interpreter. It measures peak resident memory three times,
then runs under a 64 MiB virtual address space limit. A separate instrumented
build records allocations and bulk copies. It fails if a tracked allocation
remains live at exit.

The table gives median peak RSS in KiB for Linux x86-64 with GCC 13.3 at
-O1. The baseline is commit `fa0e7f9`. Both versions used 1,100,000 logical
elements and 5,000,000 steps. The old compiler exhausted the 64 MiB limit
in the outer, condition, growth, update and nested cases. All nine current cases
passed. Host RSS can vary across runs.

| Case | Baseline KiB | Current KiB | Peak storage bytes | Peak record bytes | Allocation calls | Bulk copy bytes |
|---|---:|---:|---:|---:|---:|---:|
| [Local arrays](local.l) | 3184 | 1780 | 160000 | 80 | 202 | 0 |
| [Write to an outer variable](outer.l) | 104776 | 1784 | 240000 | 120 | 402 | 8000000 |
| [Test in body](body.l) | 2520 | 1652 | 80000 | 40 | 202 | 0 |
| [Test in condition](condition.l) | 103792 | 1652 | 80000 | 40 | 202 | 0 |
| [Preallocate](reserved.l) | 3184 | 1656 | 160904 | 120 | 6 | 80000 |
| [Grow by one](growth.l) | 104816 | 1912 | 241696 | 160 | 206 | 8080000 |
| [Update](update.l) | 104776 | 1656 | 80000 | 40 | 2 | 0 |
| [Nested update](nested.l) | 206268 | 1796 | 240416 | 200 | 10 | 160000 |
| [Write through a view](view.l) | 3184 | 1784 | 160104 | 120 | 6 | 80000 |

Each update case changes 100 elements in a vector of length 10,000. The
script compares the allocation and copy metrics with a zero-iteration run.
Both loops add zero allocation calls and zero bulk copy bytes. The nested
case starts with two occurrences of the same immutable row. Initialization
copies 80,000 bytes per private row. The original row stays in its arena.

The outer assignment case reads the source after each assignment. Each
promotion copies 80,000 bytes into the target arena. The growth case
copies an initialized prefix 100 extra times. Preallocation saves that
work when the required capacity is known.

The [meter](meter.c) counts malloc and calloc requests from the generated
translation unit. In these direct-backend cases, malloc supplies arena records
and calloc supplies storage, including buffer descriptors.
The meter records the peak of each category independently. Bulk copy bytes
count memmove calls with compiler expansion disabled. They exclude scalar
assignments, library internals and other memory traffic. RSS runs use the
ordinary allocator without instrumentation. See [native storage](../../docs/native-memory.md).
