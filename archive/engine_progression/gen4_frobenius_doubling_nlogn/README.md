# Gen 4 · Planned Frobenius doubling

**Status — design slot.** The target is exact signed Welch amplitudes and exact Born sampling at widths up to roughly one million qubits, with $\widetilde O(n)$ bit work for suitable degrees admitting a Type-2 Gaussian normal basis.

The proposed change replaces the sequential pass over $h$ slots with composition of power-of-two blocks of the repeating bulk transition. A Frobenius shift supplies the conjugate copy of a block needed to double its length. In a normal basis this shift is a cyclic permutation of coordinates. Sparse transition matrices, fast multiplication in the Type-2 basis, and explicit handling of the first and last slots are the ingredients for the target bound.

A future snapshot belongs here with its own `folded_carries/`, `build.sh`, and verifier. To register it in the progression, compare exact physical-word amplitudes, covariance and support to Gen 3 on common fields, then add isolated benchmark cells. The million-qubit figure is a design target awaiting an end-to-end measurement.
