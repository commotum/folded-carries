# Gen 4 at 10,000,001 qubits

The signed plan needs **318.411 GiB of budget with 128 workers**, including the allowance for runtime overhead and both native schedules. A 450,000,000,000-byte allocation leaves 108,108,656,141 bytes above that threshold. The dry run verifies the schedules and native transform dimensions without constructing a period ring. Runtime and peak RSS for a full 10M evaluation still require a compute-node measurement.

## Period and schedule

Trial division verifies the two prime factors of the degree, 11 and 909,091, and the period prime `p = 2n + 1 = 20,000,003`. For the three prime divisors of `p−1`, the residues of `pow(2,(p-1)//f,p)` in divisor order `(2, 11, 909091)` are **20,000,002, 6,401,120, 4,194,304**. None equals one, and `pow(2,p-1,p) == 1`. Thus 2 has order 20,000,002. The type-2 subgroup generator is −1 mod `p`. The public lookup returns the precertified period immediately.

The cyclic product needs 40,000,005 linear slots. The transform uses `N = 2²⁶` and stores `M = 2²⁵` unsigned 32-bit words per operand. The transform prime satisfies `q − 1 = 3 × 2³⁰`. The order-`N` root is 247,425,463. Raising it to `N/2` gives −1 modulo `q`.

| Compiled mode | Bulk levels incl. seed | Scheduled products | Bulk products | Peak live slots | Largest bulk fan-in | Terminal fan-in |
|---|---:|---:|---:|---:|---:|---|
| Support | 35 | 22,292 | 22,222 | 164 | 10 | Q 42 |
| Signed | 35 | 265,414 | 264,974 | 1,044 | 31 | Q 42, T 205 |

There are 34 joins after the seed, ending at length 4,999,999, then one terminal contraction. The totals include the compiler's recipe and closing operations. Actual products depend on scalar shortcuts, repeated terms and identical rows.

## Reconstruction and worker scheduling

Both forward kernels lift residues 0 through 7 to `0,1,2,3,-4,-3,-2,-1`. Each digit product has absolute value at most 16. A batch of five cyclic products has coefficient magnitude at most **1,600,000,240**, leaving **10,612,496** below `(q-1)//2`. For six, the upper bound is 1,920,000,288. Using the asymmetric digit-product range from −12 to +16 also yields a cap of five. The signed cap is consequently `(q-1)//(32*p) == 5`. Binary products keep their unsigned cap of 161. The inverse folds modulo `q`, subtracts `q` from residues above its midpoint for signed reconstruction, and takes the low three bits. Unsigned subtraction makes those bits portable.

On the unsimplified dense signed schedule, the cap change takes bulk inverses from **100,488 to 65,777** (34.54% fewer) and terminal inverses from **83 to 50**. Forwards and operand-cache sizes stay the same. End-to-end speedup depends on transform time, memory bandwidth and the canonicalized input rows.

Workers claim tasks from an atomic index. Each forward writes one operand buffer. Bulk destinations run in descending estimated work order and each has one writer. Terminal destinations split into independent NTT batches or packed products. Workers merge complete raw cyclic partials under the destination lock using exact modular addition or XOR, then check scalar descent. The calling thread counts toward the 1–128 worker ceiling. Small transforms use smaller teams. At `p ≥ 2²⁰`, automatic support selection uses the NTT directly to avoid timing a full Karatsuba product during setup.

## Memory audit

The first maximum occurs at bulk length 18. The bound treats every referenced slot as independently dense. The signed peak with only its own native plan loaded has the following components.

| Allocation | Exact bytes |
|---|---:|
| Two period index tables | 120,000,016 |
| Two root tables and three phase/fold tables | 671,088,640 |
| Two packed inputs | 2,500,016 |
| Six compact letters | 60,000,006 |
| Native signed schedule | 2,261,836 |
| Seed + previous + destination blocks, `(133+1044+1044)*n` | 22,210,002,221 |
| Cached half-spectra, `2088*M*4` | 280,246,616,064 (261 GiB) |
| Scratch per active destination worker, `4*M+p+n` | 164,217,732 |

A signed worker reuses its 128 MiB MAC accumulator for the inverse. It also holds a 20,000,003-byte cyclic sum and up to 10,000,001 transient compact bytes. The destination block already includes its output. Worker scratch totals **10,509,934,848 bytes at 64** and **21,019,869,696 at 128**. Standalone recipe products can use two half-spectra. The estimator checks their parallel depth widths separately, along with initialization, packed Karatsuba recursion, terminal reductions and support calibration.

| Mode | Workers | Numerical buffers + native plan, bytes | Budget incl. reserve, bytes | Budget with both native plans, bytes |
|---|---:|---:|---:|---:|
| Support | 64 | 55,865,892,856 | 59,464,493,867 | 59,466,868,795 |
| Support | 128 | 66,455,828,216 | 71,120,796,907 | 71,123,171,835 |
| Signed | 64 | 313,822,403,647 | 330,318,830,198 | 330,319,041,357 |
| Signed | 128 | 324,332,338,495 | 341,891,132,700 | 341,891,343,859 |

The reserve is 256 MiB + 8 MiB per worker + 5% of the payload rounded up. Page rounding, native container metadata, Python, allocator arenas and stacks affect RSS. For example, rounding the signed bulk phase's mmap-backed arrays to 4 KiB pages adds 5,629,709 bytes at 64 workers and 5,834,253 at 128. Large Linux numerical buffers use anonymous mappings with immediate `munmap` on destruction. A contraction releases its operand cache and workspaces before writing a checkpoint or allocating the next level's cache.

| Audit surface | Bounds and representation |
|---|---|
| `ring.hpp` | Checks `uint64_t(n)*t+1` before layout allocation. Modular coset products widen before multiplication. Compact/cyclic offsets and packed-word strides use 64-bit-capable sizes. Shift counts are bounded, including the separate full-word mask case. |
| `kernels.hpp`, `buffer_allocator.hpp` | Require a 64-bit-capable `size_t`. NTT extents, dyadic partners, recursive strides, packed scratch and byte extents use it. The period limit bounds `N ≤ 2³⁰`. Field products use unsigned 64-bit arithmetic. Allocation checks `count*sizeof(T)` before multiplication. |
| `evaluator.hpp` | Each operand owns its own spectrum. A flattened array would take 70,061,654,016 words. Schedule IDs index compact slots only. Workers have separate scratch and counters. Lazy shared NTT tables initialize once. |
| `_schedule.py`, `engine.cpp`, `welch_doubling.py` | Python computes costs and offsets with arbitrary precision. Serialization checks each narrowing to signed 32-bit words, including the −1 missing-slot sentinel. The C ABI and ctypes agree on `int32_t*`, `size_t` counts, worker dimensions, output types and binary-buffer lengths. The dry run walks every register reference. At this width `p² = 400,000,120,000,009`. |

The remaining 32-bit fields hold residues, coset labels, bounded schedule counts and dimensions. The native limit `p ≤ 2²⁹` and the even type give `n < 2²⁸`, so the largest closing-degree expression `7*(D+1)` fits in a 32-bit integer. A packed word always handles at most 64 digits. The Montgomery low-word wrap and the low-three-bit projections are intentional unsigned arithmetic.

## Checkpoint and restart

Use `engine.residues(y, checkpoint_dir=directory)` or set `WD_CHECKPOINT_DIR`. An explicit directory takes precedence. With checkpointing disabled, the evaluator performs no checkpoint hashing, copying or I/O. Use one persistent directory per input pair and mode. The directory needs a filesystem shared across restarts that supports advisory locks, same-directory atomic replacement and fsync.

Each committed file starts with a JSON line containing the format version, `n`, `p`, `t`, input SHA-256 values, mode, plan hash, byte order, zero-based `level_idx`, chain length, block length and slot count. Tag and alias tables preserve scalars and shared operands. Unique vectors stream directly between their native buffers and the file. A SHA-256 trailer covers header and payload. The writer fsyncs the temporary file, replaces `welch-level.chk`, then fsyncs its directory under a single-writer lock. The old file stays usable until replacement. The two generations together occupy at most **20,880,012,432 bytes** of file contents (19.446 GiB).

A fresh engine drops a stale temporary file, validates identity, slot bounds and digest, rebuilds the seed when needed, and executes the suffix beginning at `level_idx+1`. A final bulk checkpoint can replay the terminal contraction. Mismatches and corruption raise errors. Stats expose the restored index and the levels computed in this call. Seed rebuild time at 10M remains unmeasured.

## Reproduction

```sh
doubling_engine/build.sh
python3.12 verify_doubling_cpp.py --verify-10m-plan
python3.12 verify_doubling_cpp.py --verify-workers
python3.12 verify_doubling_cpp.py --verify-checkpoint 251
python3.12 verify_doubling_cpp.py --verify-checkpoint 9995
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror -pthread doubling_engine/bench_kernels.cpp -o /tmp/wd-bench
/tmp/wd-bench --verify-batches
```

The local shared library built warning-free with GCC 13.3 and the requested flags. Rebuild inside the matching EPYC compute allocation with GCC 14.3 because the build uses `-march=native`. Local Python 3.12.3 verification covered the following.

- The 10M dry run took 3.97 s on one thread with 124,756 KiB peak RSS.
- At `n=251`, the 1/4/16/32/64-worker results matched the independent Python evaluator's `(1, 7, 0)`. NTT and packed support both returned true. The 32/64 cases together took 0.407 s on a four-CPU affinity mask. Clang ThreadSanitizer reported no race in the four-worker signed and both support paths.
- The native batch test checked the forward encoding, full-size coefficient extremes, all-4 and negative products, and every output coefficient of generic and Gaussian transforms using actual `[5]` and `[5,1]` flushes on small arrays. The same tests passed on the scalar fallback with undefined-behavior sanitization. Small independent direct-spectrum and covariance checks passed, including higher even period types.
- A dense `n=251` input resumed at index 5, reproduced `(1, 7, 0)`, retained the old checkpoint across a failed replacement, and rejected a different label and a damaged digest.
- At `n=9,995`, a 4.90 s cutoff interrupted the scalar-subfield run after committed index 11. A fresh process read that checkpoint, verified the recomputed seed and exact suffix, and matched uninterrupted `(-1, 3, 6)` in 2.94 s including the baseline. The single-process test reached the five-second cutoff during checkpoint publication. `--verify-checkpoint 9995 --dense` exercises nonconstant inputs on a compute node.

For a dedicated 450 GB Slurm job, `memory_budget_gib=350` admits either plan at 128 workers. At 10M the evaluator also checks visible Linux node availability, cgroup v1/v2 headroom and finite address-space limits before numerical work, even when the optional budget is omitted. For a kernel-enforced process ceiling, set `ulimit -Sv 393216000` in the job's launch shell before starting Python (375 GiB). A mapping beyond that limit fails allocation. Whole-job OOM immunity depends on other processes, kernel charges and filesystem cache. Actual RSS is available from `engine.stats()["peak_rss_kib"]` and Slurm accounting.
