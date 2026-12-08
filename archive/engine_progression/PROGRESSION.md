# Folded carries · Engine progression

All four runnable generations compute the same exact Welch Walsh integer $W(a,y)$ over $\mathbf F_{2^n}$. For odd $n=2h+1$ and nonzero $a$, its possible values are $0,\pm2^{h+1}$. The physical amplitude is $W(a,y)/2^n$. Exactly half the words have nonzero amplitude, all with equal Born probability. A dedicated support graph tests uniform proposals until the first hit, giving an exact draw in two proposals on average.

## What changed

| Generation | Graph and arithmetic | Precision and storage | Scale |
|---|---|---|---|
| [0 · v10](gen0_v10_baseline/README.md) | Generic reachability and reverse liveness. General $O(n^9)$ ring-operation bound, dense $O(n^3)$ Gram inverse. | Full $L$. C++ contracts one or two limbs per coefficient. | Benchmark through 61. Comparison probes 123 under a 30 s limit. |
| [1 · Constant slack](gen1_constant_slack_wide_n3/README.md) | Direct $O(n)$ Welch graph. Arbitrary-width ring products and $O(n^2)$ Euler trace-dual construction. $\widetilde O(n^3)$ bit work per query. | Full $L=\Theta(n)$. Stores all conjugates and materializes a buffer of all live slot powers. | Compared through 251. |
| [2 · Valuation normalization](gen2_valuation_norm_1t_n2/README.md) | Strips guaranteed powers of two from carry states. Fuses slot evaluation and contraction. $\widetilde O(n^2)$ bit work. | Narrow work precision $P$. Nontrivial conjugate orbits still store $n$ rows of length $n$. | Single-threaded stored-orbit runs through 2,001 in Track 3A. |
| [3 · Streaming and threads](gen3_streaming_16t_n2/README.md) | Packed PCLMUL Karatsuba and a C++17 worker pool shared across slots of one query. $\widetilde O(n^2)$ bit work. | Same $P$. Three seed rows per nontrivial coefficient on the streaming path. | Session B completed 10,001. At 100,001 it validated the field, constructed both graphs and timed slot probes. |
| [4 · Frobenius doubling](gen4_frobenius_doubling_nlogn/README.md) | Planned sparse doubling and Type-2 Gaussian normal-basis arithmetic. Target $\widetilde O(n)$ bit work at suitable degrees. | Design slot. | Target about one million qubits. |

The bounds describe Welch evaluation. The Gen 0 bound counts ring operations. The later bit bounds include the cost of fast ring arithmetic and suppress logarithmic factors. The benchmark reports elapsed time for the implementations on the host that runs them.

**0 → 1.** Signed queries need moments only through $h+2$, and support through $h+1$. This fixes the slack over the minimum closing degree $h+1$. For $h\ge8$ the planner has 39 signed starts and 19 support starts. Each new slot adds a bounded amount of work. Track 2A emits this graph directly. Track 1C computes the trace-dual basis from the defining polynomial and its derivative. Tracks 1B, 2B and 2C connect exact NTT/CRT ring arithmetic, wide contraction and precision-ramped Teichmüller lifts. [Gen 1 track-to-file map](gen1_constant_slack_wide_n3/README.md)

**1 → 2.** The signed target is $L=2+v_2((h+2)!)$ bits and support needs $L=1+v_2((h+1)!)$. Track 3A factors each carry state into a power of two times a residual ring element. The signed residual needs $P=\max(3,2+v_2(h+2))$ bits, and support needs one. At $n=251$ this changes the signed multiplication from 122 bits per coefficient to 3. The kernel computes powers for one slot, advances the live states, and reuses the workspace for the next slot. [Precision plan](gen2_valuation_norm_1t_n2/folded_carries/carry_precision.hpp) · [Fused kernel](gen2_valuation_norm_1t_n2/folded_carries/carry_kernel.cpp)

**2 → 3.** Each retained orbit costs about $8n^2$ bytes at one limb per coefficient. The streaming engine stores seeds at $0,h,2h$ and advances two cursors by squaring. It selects this path for narrow native Welch queries at $n\ge257$. The pool distributes work within a query and combines contributions deterministically. The 501 comparison exercises streaming. The 31 and 61 smoke rows exercise the small-width path. [Conjugate cursors](gen3_streaming_16t_n2/folded_carries/eval_slot_powers_wide.hpp) · [Worker pool](gen3_streaming_16t_n2/folded_carries/slot_workers.hpp)

## Snapshot provenance

The supplied `gen0_v10/folded_carries/` and `verify.py` are byte-identical to their `gen2_track3a/` counterparts. The original repository confirms that commit `20d10c61b2f7b26a8ad435e76c240e2202e25dda` already includes Track 3A. For Gen 0, the archive uses the baseline files preserved by Track 1B. Every package file and the verifier match the corresponding blob at the parent commit `8da82e2e24c9daf91bef61400cd38d0902f6150f`. The native cap is $L\le128$ and the generic native planner requires $J<128$. The default signed formula needs only 59 bits at $n=123$, so the 123 comparison limit is a runtime decision.

Gen 1 is a five-track integration. Its verifier retains the v10 suite with one update at $p=129$, where it checks the native result against the Python graph. Gen 2 and Gen 3 preserve the package and verifier from their respective supplied snapshots byte for byte. Each generation loads its own shared library.

## Reproduce

Use Linux, Python 3.13+, Bash and g++ with C++17 support. The Python code uses the standard library. Each build uses `-std=c++17 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror`. Gen 3 adds `-pthread`. Rebuild on the target CPU because the shared objects use `-march=native`. Run these commands from `engine_progression/`.

```bash
set -e
for dir in gen[0-3]_*; do
    (cd "$dir" && ./build.sh && PYTHONPATH=. FOLDED_CARRIES_THREADS=1 python3 -B verify.py)
done
(cd gen3_streaming_16t_n2 && PYTHONPATH=. FOLDED_CARRIES_THREADS=16 python3 -B verify.py)
python3 -B compare_progression.py
python3 -B benchmark_progression.py --smoke
```

The comparison uses a fresh one-thread Python process for each generation and degree. It checks $y=0$, three distinct nonzero physical words with signs $0,+1,-1$, and the exact zero-slack support decision on all four. On the negative witness it separately checks $W(ac^d,c\beta)=W(a,\beta)$ in trace coordinates, where $d=2^h+3$. It compares reduced rational amplitudes and exact field words. Use `--degrees 31 501` to replay selected widths. [Comparison runner](compare_progression.py)

| Degree | Generations requested by the comparison |
|---|---|
| 15, 31, 61 | 0, 1, 2, 3 |
| 123 | 1, 2, 3 plus 0 if its entire isolated case finishes in under 30 s |
| 251 | 1, 2, 3 |
| 501 | 2, 3 |

The smoke benchmark runs eight serial cells at 31 and 61, each in a fresh one-thread process. Setup includes canonical field selection and construction of the signed model. Signed time is the median of three distinct uncached physical-word queries. Support setup is incremental, followed by a support query at $y=5$. The seeded draw calls the public exact sampler and counts every proposal. Each child reads its own Linux `VmHWM`, in KiB, after the draw and its support check. The report also gives decimal MB. Rows at each width must agree on the field, signed outputs, support, accepted word, proposal count and full SHA-256. [Benchmark runner](benchmark_progression.py)

For a separate high-scale run use `python3 -B benchmark_progression.py --full`. Widths are 31, 61, 123, 251, 501, 1,001 and 2,001. The per-generation caps are 61, 251, 2,001 and 2,001 respectively. Full mode adds 16-thread cells for Gen 3. Both modes write JSON and a matching Markdown table, and accept `--out path.json`.

## Archived validation run

GCC 13.3.0 built all four kernels with zero warnings on an AMD Ryzen Threadripper 2950X. With Python 3.13.5, the default native verifier passed **9,778 deterministic checks per configuration** for Gen 0, Gen 1, Gen 2, Gen 3 with one thread, and Gen 3 with 16. Gen 1 also matched the Python reference on complete moment vectors at 129 and 193 bits.

The cross-generation comparison passed **all 20 included cells** through degree 501. Gen 0 finished the degree-61 case in 13.687 s. At 123 its process hit the 30 s deadline and returned control after 30.385 s including termination. Gens 1–3 completed that degree and agreed on every result.

All eight single-threaded smoke rows agreed at their respective widths. At $n=61$, Gen 0 spent 5.400 s on signed setup and peaked at 387.86 MB. Gen 1 spent 0.011 s on setup and peaked at 30.20 MB. The signed median then fell from 0.078 s in Gen 1 to 0.048 s in Gen 2. All four returned $W(3,5)=0$ and accepted the same Born word, `0x17e01ede578a15ad`, on proposal two. This run used only the smoke benchmark. [Timing table](progression_smoke.md) · [Full-precision measurements, labels and hashes](progression_smoke.json)
