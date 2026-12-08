# Gen 1 · Constant-slack Welch graph at full precision

For odd field degree $n=2h+1$, the signed Welch evaluator needs moments through $J=h+2$, and the support predicate needs moments through $J=h+1$. Track 2A uses that fixed slack to construct only live carry states, with a special first layer for the wraparound seam. The number of layers, live edges and planning operations is $O(n)$.

Each ring coefficient still carries all $L$ guard bits. The signed path uses $L=2+v_2((h+2)!)$, and the support path uses $L=1+v_2((h+1)!)$. At degree 251 those precisions are 122 and 121 bits respectively. A ring element has $n$ coefficients and each orbit stores $n$ elements, so the stored orbit alone occupies $8n^2\lceil L/64\rceil$ bytes. Quasilinear ring multiplication across a linear number of slots gives the signed query its $\widetilde O(n^3)$ bit-work bound.

| Track | Where to look | Contribution |
|---|---|---|
| 1B | `folded_carries/ring_rl.hpp` | Arbitrary-width coefficient limbs and exact NTT convolution with CRT reconstruction. |
| 1C | `samplers.py`, `finite_field.py`, `gf2_invert.hpp` | Euler's trace-dual basis via synthetic division uses $O(n^2)$ bit work. Generic inverse calls can use packed binary elimination. |
| 2A | `welch_automaton.hpp`, `welch_automaton.py` | Builds constant-slack seam and bulk transitions for signed and support queries. |
| 2B | `native_powers.py`, `eval_slot_powers_wide.hpp`, `carry_contract_wide.hpp` | Evaluates live slot powers at full width and passes their limb buffer to a separate contraction pass. |
| 2C | `teichmuller_wide.hpp`, `native_kernel.py` | Ramps precision during Teichmüller lifting, then supplies a full table of Frobenius conjugates in 2B's limb layout. |

The integration combines 2B's RingRL operations with 2C's polynomial-product reducer. The planner exports exact binomial representatives for the wide factor buffer, and the fixed coefficient's native orbit is cached across queries.

## Build and verify

Run both commands from this directory.

```sh
./build.sh
PYTHONPATH=. PYTHONDONTWRITEBYTECODE=1 python3 verify.py
```

The build produces `folded_carries/_carry_kernel.so` for the host CPU using g++ and C++17. The default verification suite passed 9,778 deterministic checks with the native library loaded. The sole change to the v10 suite replaces the expected rejection at 129 bits with an equality check against the Python graph. An additional integration check compared complete native and Python moment vectors at 129 and 193 bits for three coefficient pairs at each precision.
