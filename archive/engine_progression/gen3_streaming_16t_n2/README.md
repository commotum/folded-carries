# Gen 3 · Streaming conjugates and threaded contraction

The Session B snapshot keeps Gen 2’s work precision. At $n\ge257$, for narrow native Welch queries, the lift supplies three rows per nontrivial coefficient at conjugate indices $0,h,2h$. Two cursors advance by squaring, and the third seed supplies the first slot’s wraparound term. This reduces conjugate storage from $n$ rows to a constant number of rows, each of length $n$. Smaller widths keep the stored-orbit path. [Seed construction](folded_carries/teichmuller_wide.hpp) · [Slot evaluator](folded_carries/eval_slot_powers_wide.hpp)

Packed carryless Karatsuba uses PCLMULQDQ leaf products on supported x86 CPUs. The contraction shares slot powers between carry starts and combines terminal contributions in a deterministic order. Its C++17 worker pool lives for one query and is reused across its slots. Parallel execution changes wall time while keeping the $\widetilde O(n^2)$ work bound. [Binary products](folded_carries/narrow_product.hpp) · [Worker pool](folded_carries/slot_workers.hpp)

The prior Session B run completed a signed query and a seeded Born draw at $n=10{,}001$. At $n=100{,}001$ it completed setup and timed 50- and 100-slot probes. The canonical binary moduli it certified were $X^{10001}+X^{1328}+1$ and $X^{100001}+X^{17433}+1$. Both are encoded in the [field table](folded_carries/finite_field.py).

The package and verifier are copied from `sources/gen3_session4b`. Build once, then verify each thread configuration from this directory.

```sh
./build.sh
FOLDED_CARRIES_THREADS=1  PYTHONPATH=. python3 -B verify.py
FOLDED_CARRIES_THREADS=16 PYTHONPATH=. python3 -B verify.py
```

`FoldedPower(..., threads=16)` sets the count explicitly. Omitting it reads `FOLDED_CARRIES_THREADS`, with a default of one. `set_threads(k)` updates an existing model and its support engine.

## Replay the 10,001-qubit result

Run this Python example from this directory when budgeting for a high-scale query. Session B measured 171 s for the signed query on 16 threads on a Threadripper 2950X. Its 1-thread and 16-thread runs agreed on the signed integer and the entire sampled word.

```python
from hashlib import sha256
from random import Random
from folded_carries import FoldedPower, irreducible_modulus

n, a = 10_001, 3
model = FoldedPower(irreducible_modulus(n), a, "Welch", threads=16)
assert model.walsh(5) == 1 << 5001
rng = Random(503068 + 1009 * n + a)
word = model.sample(rng.getrandbits, zero_slack=True)
digest = sha256(word.to_bytes((n + 7) // 8, "little")).hexdigest()
assert digest == "8caa93e21441e8efedf911f40d76f4b1fd7bff556eb9a89b138e0f9aa94e830f"
```
