# Gen 2 · Valuation-normalized contraction

Track 3A keeps the constant-slack graph and assigns a guaranteed power of two to each state. For an incoming edge the guarantee is the sum of the source valuation, the factor valuation and the local power valuation. Taking the minimum across incoming edges gives the destination shift. The kernel strips those shifts before multiplication and restores them when it emits terminal moments. [PrecisionPlan](folded_carries/carry_precision.hpp)

For Welch at $n=2h+1$, the resulting work precision is $P=1$ for support and $P=\max(3,2+v_2(h+2))$ for the signed query. For example, at $n=251$ the signed guard stays at 122 bits, while the bulk arithmetic uses 3 bits. A fixed number of live states per slot and fast narrow polynomial products give $\widetilde O(n^2)$ bit work. Packed binary PCLMULQDQ, narrow-digit Karatsuba and a single-prime NTT serve different widths and operand sizes. [Narrow products](folded_carries/narrow_product.hpp)

`carry_eval_and_run_wide` consumes each slot’s powers immediately. The engine still stores the Frobenius orbit of each nontrivial active coefficient. With one 64-bit word per coefficient this takes $8n^2$ bytes per full orbit. This single-threaded design was exercised through $n=2{,}001$ in Track 3A. [Fused contraction](folded_carries/carry_kernel.cpp) · [Orbit storage](folded_carries/engine.py)

The package and verifier are copied from `sources/gen2_track3a`. Run from this directory.

```sh
./build.sh
PYTHONPATH=. python3 -B verify.py
```
