# Gen 4 Welch evaluation

The engine accepts physical labels in an even-type Gaussian normal basis. Bit $j$ selects $\eta_j$. In the Python API, `1` encodes the first basis element and `(1 << n) - 1` encodes the field identity. The constructor accepts a nonminimal certified even type through `period_type`.

## End-to-end measurements

Wall time is in seconds. VmHWM is in KiB. The covariance rows evaluate transformed inputs on a fresh engine.

| Degree | Workers | Operation | Seconds | VmHWM KiB | Result |
|---:|---:|---|---:|---:|---|
| 9,995 | 16 | Born | 0.167599 | 32,852 | 1 proposal |
| 9,995 | 16 | covariance transform | 0.006740 | 32,852 | full-degree pair |
| 9,995 | 16 | signed | 3.307553 | 379,164 | (-1, 1, 4) |
| 9,995 | 16 | signed covariance | 2.413510 | 379,164 | (-1, 1, 4) |
| 9,995 | 1 | Born | 0.516962 | 379,164 | 1 proposal |
| 9,995 | 1 | signed | 22.066700 | 470,040 | (-1, 1, 4) |
| 9,995 | 1 | covariance transform | 0.003769 | 470,040 | full-degree pair |
| 9,995 | 1 | signed covariance | 21.080363 | 475,564 | (-1, 1, 4) |
| 100,001 | 16 | Born | 2.807117 | 55,008 | 1 proposal |
| 100,001 | 16 | covariance transform | 0.059900 | 55,688 | full-degree pair |
| 100,001 | 16 | signed | 38.369844 | 2,542,904 | (1, 3, 7) |
| 100,001 | 16 | signed covariance | 37.086186 | 2,562,592 | (1, 3, 7) |
| 100,001 | 1 | support | 20.981651 | 2,562,592 | supported |
| 1,000,001 | 16 | Born | 223.684422 | 3,174,724 | 3 proposals |
| 1,000,001 | 16 | covariance transform | 0.412569 | 3,174,724 | full-degree pair |
| 1,000,001 | 16 | support covariance | 75.301552 | 3,174,724 | supported |
| 1,000,001 | 16 | signed profile | 94.409360 | 19,618,644 | 8 complete levels |
| 1,000,001 | 16 | signed | 530.960098 | 19,843,508 | (-1, 7, 5) |
| 1,000,001 | 16 | signed covariance | 535.476423 | 20,406,076 | (-1, 7, 5) |

Signed results are tuples of sign, $Q$ and $T$. At 9,995, the two thread counts returned the same complete Born label, the same transformed inputs, and identical signed moments before and after covariance. At 100,001, the single-thread support predicate accepted the same label as the parallel sampler. The final 16-thread signed schedules used 24,670 forward and 14,563 inverse transforms at 9,995, and 34,460 forward and 20,876 inverse transforms at 100,001. The Born runs at these two widths used packed products throughout the transfer.

The million-degree signed evaluation used 42,647 forwards and 26,018 inverses, including the input lifts, local recipes and seam. The nonzero coefficient was exactly $-2^{500001}$. Independent evaluation at the transformed inputs reproduced both mod-8 residues and the sign. These two signed runs started in fresh processes using the previously verified accepted label.

An earlier full-spectrum build took 666.892195 s for a different million-degree Born draw (seed 401, six proposals). Its independent support covariance check took 125.257737 s and its process peak was 6,054,040 KiB. The final-build table uses the separately seeded draw and half-size spectra. Another CPU workload was active during the benchmarks.

The SHA-256 digests below identify the accepted physical labels, serialized as exactly `(n+7)//8` little-endian bytes.

| Degree | Seed | Accepted proposal | SHA-256 |
|---:|---:|---:|---|
| 9,995 | 401 | 1 | `cfb842b19866ace24fea823655aa113a944d79bfadc0f257785555e677937228` |
| 100,001 | 401 | 1 | `5612ae9e943378f01bf01c0c4880b0ba62d4e90b0ffbfda039ce69c01bb63524` |
| 1,000,001 | 4 | 3 | `6b69bd388c5e6c55d3dedf7492a361b6daf1e61331a8d58bbfa68fe3be4e6231` |

## Build and reproduce

```sh
./doubling_engine/build.sh
python3 verify_doubling_cpp.py
python3 verify_doubling_cpp.py --scale 9995
python3 verify_doubling_cpp.py --scale 100001
python3 verify_doubling_cpp.py --scale 1000001 --million-levels 8
WD_TRACE_LEVELS=1 python3 verify_doubling_cpp.py --scale 1000001 --million-full-signed
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror -pthread doubling_engine/bench_kernels.cpp -o /tmp/wdbench
/tmp/wdbench
```

```python
from random import Random
from doubling_engine import WelchDoublingEngine

with WelchDoublingEngine(9995, a_bits=1, threads=16) as engine:
    y, proposals = engine.sample_born(Random(401))
    sign, q, t = engine.residues(y)
    print(proposals, sign, q, t, engine.stats()["peak_rss_kib"])
```

The shared object was built with GCC 13.3.0 on an AMD Ryzen Threadripper 2950X. Rebuild on the destination machine when moving a native-tuned binary. The C++ source includes scalar fallbacks for both AVX2 butterflies and PCLMUL carryless multiplication. The Python interface uses ctypes. One worker is the default. The calling thread takes part in parallel work and the maximum is 16 workers.

## Arithmetic and schedule

The native representation fixes cyclic slot zero to zero, so the normalized coordinate for coset `2^j H` is `c[2^j] - c[0]`. If all coordinates coincide, the ordinary scalar equals **minus** that common coordinate. Addition and scalar recognition inspect the compact coordinates. When a cyclic convolution collapses to a scalar, projection also checks every nonzero cyclic slot. The final two moment sums must descend to scalars, pass the parity check, and decode to an allowed sign.

All compact Frobenius maps rotate the period coordinates. The Teichmüller lift fuses the two inverse shifts into one rotation by −2 and squares twice modulo 8. In binary covariance, two shifts form the ordinary square and the $2^h$-power of the multiplier. Two products form $c^d$, and two more apply it and $c$ to the supplied coefficients. A zero multiplier has no inverse and is rejected. A zero nonlinear coefficient has Walsh value $2^n$ at zero and a Born point mass there, with zero proposals.

The Python compiler computes min-plus carry costs, follows requested terminal degrees backward, prunes dead components of each dual-number register, and emits a compact array of 32-bit words. Plans are reusable. Each native level reads the preceding block and, for an append, the one-letter block. It releases the old block after contraction. Local monomials share prefix products. The evaluator substitutes scalar operations, combines identical terms modulo the working precision, and shares identical operands and destination expressions. Equality checks resolve hash collisions.

| Degree | Prime | Support schedule | Signed schedule | Max live entries, support / signed |
|---:|---:|---:|---:|---:|
| 9,995 | 19,991 | 10,104 | 120,513 | 164 / 1,044 |
| 100,001 | 200,003 | 14,491 | 172,818 | 164 / 1,044 |
| 1,000,001 | 2,000,003 | 18,166 | 216,989 | 164 / 1,044 |

The nearby degree 10,001 has counts 10,604 and 125,098 and smallest type 36. All three benchmark degrees have type 2. Recalculation gives order-test residues `(127550, 194244)` at 100,001 and `(1537659, 184111)` at 1,000,001. These correct the witnesses printed in §3 of the supplied theorem. All four residues differ from one.

## Cached transforms and coefficient bounds

For each level, the evaluator caches each required left spectrum and each required shifted right spectrum once. Independent destinations accumulate products pointwise. At million-degree chain length 30, all 12,717 signed products were active. The evaluator used 2,088 cached forward transforms and 1,044 inverses for the entire level. Each destination needs one inverse per nonempty bounded batch. The right and left caches, destination scratch and previous block have level-local lifetimes. Binary compact values use one bit per normal coordinate. Signed values use one byte. Each scalar uses a tagged constant.

The NTT works over the prime $q=3\cdot2^{30}+1=3221225473$, with primitive root 5. The radix-two implementation uses Montgomery multiplication, precomputed roots, cache-sized transform blocks and AVX2 butterflies when available. The conceptual linear transform has length $N=2^{\lceil\log_2(2p-1)\rceil}$. This prevents aliasing before the exact length-$p$ fold.

Even type gives an extra speedup. Every nonscalar forward operand has zero origin and satisfies `f[i] == f[p-i]`. With $E_i=f_{2i}$, its polynomial satisfies $F(z)=E(z^2)+z^p E(z^{-2})$. A transform of length $M=N/2$ plus matching frequency pairs produces the required half spectrum. For a sum of products $H$, the first $p$ coefficients of $(1+z^{-p})H$ in the padded transform are the cyclic result. Its even time samples determine the entire result by reflection. Combining paired bins before the inverse therefore uses length $M$ in both directions. At a million qubits, a cached spectrum occupies exactly 8 MiB. A full signed doubling can require spectra from both sides. A true length-$p$ NTT over this prime would require $p\mid q-1$, which fails at all three widths.

For input digits bounded by $m$, a cyclic coefficient from $b$ positive products is at most $bpm^2$. The largest exact batch is `(q-1) // (p*m*m)`. The largest structural bulk destination has 31 signed terms or 10 binary terms at each benchmark degree. Even the million-degree signed bulk rows fit one batch. The longer terminal dot products use the same batch limiter. Duplicate multiplicities count toward this bound. Each spectral MAC reduces modulo $q$. Each inverse batch reconstructs the cyclic coefficients exactly, then adds their low bits to the destination. The million-degree dense test uses 33 products with all nonzero-slot digits equal to seven. It crosses the 32-term boundary and checks every coefficient.

| Prime | Padded $N$ | $49p$ | Signed terms per inverse | Binary terms per inverse |
|---:|---:|---:|---:|---:|
| 19,991 | 65,536 | 979,559 | 3,288 | 161,133 |
| 200,003 | 524,288 | 9,800,147 | 328 | 16,105 |
| 2,000,003 | 4,194,304 | 98,000,147 | 32 | 1,610 |

For support, `support_backend="auto"` times packed carryless Karatsuba and symmetric NTT operations on the host and estimates each level's cost from actual operand reuse, destination count and MAC count. The packed backend XOR-folds the high product bits modulo $Z^p-1$. It allocates no spectra. Forced `"packed"` and `"ntt"` allow reproducible backend comparisons. Dispatch is a cost estimate, so CPU load can change the chosen method. All arithmetic is exact.

## Single-thread kernel comparison

A dense $2\times4$ by $4\times2$ contraction performs 16 products into four destinations. Each operand is used twice. The table gives wall seconds and peak process VmHWM in KiB. The benchmark compares every output coefficient across the three paths. The full NTT column uses all padded frequencies. The symmetric column uses the Gaussian reflection property.

| Prime | Packed | Full cached NTT | Symmetric cached NTT | VmHWM KiB |
|---:|---:|---:|---:|---:|
| 19,991 | 0.000909 | 0.025749 | 0.012817 | 8,236 |
| 200,003 | 0.017225 | 0.133527 | 0.070349 | 45,064 |
| 2,000,003 | 0.848417 | 1.369775 | 0.717343 | 345,752 |

## Independent correctness checks

The default verifier evaluates the full direct Walsh spectrum for one nonlinear coefficient at each of degrees 5, 7, 9 and 11. It checks every physical support label, all integer amplitudes, the half-support count, and the self-dual Gram matrix in an independent polynomial field. A bounded-memory trace-block oracle also sums all field elements for selected generic inputs at degrees 23, 29 and 35. The degree-35 test alone sums 34,359,738,368 terms for one nonzero label.

At degrees 53, 89, 113 and 251, direct sums on fixed subfields determine selected full-field values by the Frobenius orbit identity. Generic labels covering all three signs are checked against the Python prototype's mod-8 moments. The verifier checks the covariance coefficient arithmetic by independent exponentiation. At degree 5 it also checks the two moments by literal multiset enumeration. The cases span type 2, type 4 at degree 7 and explicit type 6 at degree 5. Both forced support backends, signed residues, and complete Born draws agree across 1 and 16 threads at degree 251.

## Reading the counters

`stats()["levels"]` records the most recent transfer, with live registers, scheduled bulk products, executed nonlinear MACs, selected backend, transform counts and elapsed seconds for each chain length. The totals include the local monomials, seam and lift. The structural product count follows the theorem's counting convention and excludes the lift. `last_sample` aggregates the scheduled products and workload transforms across every proposal in the most recent Born draw. `lifetime_forward_ntts` and `lifetime_inverse_ntts` also count calibration and covariance on that handle. A limb product or a transform can execute a different number of machine instructions on different CPUs.

Each scale command starts a fresh process and uses seed 401 for the two smaller Born runs, seed 4 for a fresh million-degree Born stream and `random.Random(4001)` for the independent full-degree multiplier. It verifies that the multiplier and both transformed coefficients have full Frobenius orbit. Wall times include lazy initialization and plan compilation on the first call that uses them. Linux VmHWM is the high-water mark for the entire process up to the reported operation, so a later serial operation can inherit a preceding parallel operation's peak. Born wall time is for the observed proposal count. The theoretical mean for nonzero nonlinear coefficients is two proposals.


## Million-degree signed levels

Each row records one completed level at 16 threads. The first timing and VmHWM columns are for the original accepted label. The second pair is for the independently transformed inputs. The counts shown are for the original run. Totals in the end-to-end table also include plan setup, lifts, local recipe products and the seam.

| Length | Live entries | Scheduled products | Executed bulk MACs | Forward | Inverse | Original seconds | Original VmHWM KiB | Covariance seconds | Covariance VmHWM KiB |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 133 | 0 | 0 | 0 | 0 | 0.025991 | 610,984 | 0.023645 | 618,484 |
| 2 | 276 | 300 | 163 | 70 | 146 | 1.302917 | 1,077,036 | 1.327180 | 1,080,056 |
| 3 | 425 | 575 | 455 | 184 | 356 | 3.206812 | 2,365,064 | 3.258347 | 2,367,104 |
| 6 | 929 | 2,772 | 2,763 | 790 | 929 | 10.892638 | 8,098,280 | 11.155870 | 8,102,276 |
| 7 | 1,014 | 2,016 | 1,779 | 821 | 988 | 10.492465 | 8,929,132 | 10.422982 | 8,934,124 |
| 14 | 1,044 | 11,916 | 11,898 | 2,016 | 1,044 | 25.126999 | 18,874,200 | 25.458985 | 18,881,144 |
| 15 | 1,044 | 2,191 | 1,927 | 922 | 1,015 | 11.148970 | 18,870,528 | 11.676626 | 18,877,200 |
| 30 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.577320 | 19,620,124 | 26.982811 | 19,543,364 |
| 60 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.194220 | 19,827,064 | 26.864862 | 19,793,404 |
| 61 | 1,044 | 2,191 | 1,927 | 920 | 1,015 | 11.165487 | 19,827,064 | 11.477512 | 19,793,404 |
| 122 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 25.925287 | 19,827,064 | 26.321770 | 19,793,404 |
| 244 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.005077 | 19,836,560 | 26.551599 | 19,946,784 |
| 488 | 1,044 | 12,717 | 12,717 | 2,084 | 1,044 | 26.401757 | 19,836,560 | 26.700184 | 19,946,784 |
| 976 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.430669 | 19,836,560 | 26.828211 | 20,406,076 |
| 1,952 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.110123 | 19,836,560 | 26.805006 | 20,406,076 |
| 1,953 | 1,044 | 2,191 | 1,927 | 922 | 1,015 | 11.428688 | 19,836,560 | 11.610344 | 20,406,076 |
| 3,906 | 1,044 | 12,717 | 12,677 | 2,084 | 1,044 | 26.313809 | 19,836,560 | 26.783009 | 20,406,076 |
| 7,812 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.509625 | 19,843,508 | 26.674485 | 20,406,076 |
| 15,624 | 1,044 | 12,717 | 12,717 | 2,084 | 1,044 | 26.691956 | 19,843,508 | 26.354882 | 20,406,076 |
| 31,248 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.778087 | 19,843,508 | 25.966193 | 20,406,076 |
| 31,249 | 1,044 | 2,191 | 1,927 | 922 | 1,015 | 11.676035 | 19,843,508 | 11.370516 | 20,406,076 |
| 62,498 | 1,044 | 12,717 | 12,677 | 2,084 | 1,044 | 26.782145 | 19,843,508 | 26.530757 | 20,406,076 |
| 62,499 | 1,044 | 2,191 | 1,927 | 922 | 1,015 | 11.526285 | 19,843,508 | 11.450818 | 20,406,076 |
| 124,998 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.406997 | 19,843,508 | 26.754906 | 20,406,076 |
| 124,999 | 1,044 | 2,191 | 1,927 | 922 | 1,015 | 11.271500 | 19,843,508 | 11.532488 | 20,406,076 |
| 249,998 | 1,044 | 12,717 | 12,717 | 2,088 | 1,044 | 26.264697 | 19,843,508 | 26.332518 | 20,406,076 |
| 249,999 | 1,044 | 2,191 | 1,927 | 922 | 1,015 | 11.499379 | 19,843,508 | 11.480947 | 20,406,076 |
| 499,998 | 410 | 5,073 | 5,073 | 2,088 | 410 | 16.505381 | 19,843,508 | 16.376443 | 20,406,076 |
| 499,999 | 265 | 522 | 444 | 386 | 253 | 3.916662 | 19,843,508 | 3.743945 | 20,406,076 |
