# Gen 0 · v10 baseline

The original evaluator builds a general carry graph by forward reachability and reverse liveness pruning. Its general Welch bound is $O(n^9)$ ring operations. The C++ contraction stores each coefficient in one or two 64-bit limbs. To turn a physical output word into a field trace coordinate, Python constructs the dense trace Gram matrix and inverts it by binary elimination, a cubic setup step. See [DigitGraph](folded_carries/engine.py), the [native kernel](folded_carries/carry_kernel.cpp), and [trace_coordinates](folded_carries/samplers.py).

**Provenance.** The package and `verify.py` match every corresponding Git blob at `8da82e2e24c9daf91bef61400cd38d0902f6150f`, the parent of `20d10c6`. Those same baseline files survive in the supplied Track 1B directory. Commit `20d10c6` and the supplied `gen0_v10` archive both contain the later Track 3A engine, archived here as Gen 2.

**Native limits.** The contraction accepts $L\le128$ and the generic native planner requires $J<128$. For example, at $n=123$ the default two-moment signed formula has $J=63$ and $L=59$. Generic graph construction is already expensive at this width. The comparison runner gives the whole case 30 seconds. The benchmark runner caps this generation at 61.

Run from this directory on the machine that will execute the kernel.

```sh
./build.sh
PYTHONPATH=. python3 -B verify.py
```

The verifier checks that a native-planned graph rejects a 129-bit ring. This check marks the boundary later crossed by Gen 1.
