# folded-carries

Standalone reproducibility artifact, zero-dependency Lean 4.32 formalization,
extended benchmark suite, and APS PRX Quantum REVTeX 4.2 manuscript for
[*Folded 2-Adic Cyclic Carries: Exact Classical Simulation Beyond Quantum
Resource Barriers*](paper/folded_carries.pdf).

This repository contains the paper, a zero-dependency Python 3.13 + optional
C++17 `-O3` implementation of the bidirectional folded-carry evaluator, exact
Born samplers (including Welch zero-slack 1-bit sampling and exact Dobbertin
sampling in $\le 5$ expected proposals), blind permutation and global
$\mathrm{GL}(W,\mathbb{F}_2)$ recovery routines, and unified Pauli-correlation
resource-separation certificates, together with a zero-dependency Lean 4.32
formalization of core algebraic identities, instantiated state theorems, and
conditional separation inequalities.

## Python verification

Python 3.13 or later is required, using only the Python standard library (a
C++17 compiler is used automatically if present to compile `carry_kernel.cpp`
for the native bidirectional folded-carry kernel and streaming zero-RAM direct
brute-force oracle, with a pure-Python fallback).

```sh
python3 verify.py
```

A successful run ends with:

```text
[PASS] Theorem 1 (folded carries & pullbacks): 7602 exact checks in ...
[PASS] Theorem 2 (triple resource separation & controls): 46 exact checks in ...
[PASS] Theorem 3 (trace-zero, perturbation, perm, global GL): 2130 exact checks in ...
PASS all: 9778 deterministic checks in ...
```

Pass `--full` to run the exhaustive $6! = 720$ wire-permutation sweep and full
$n = 10$ Dobbertin / $n = 11$ Niho-2 spectral checks:

```sh
python3 verify.py --full
```

The verifier checks:

- **Arithmetic width, folded carries & exact samplers (Theorem 1, Proposition 1,
  Corollary 1, Theorem 2):** exhaustive signed Walsh spectra against dense
  Walsh–Hadamard transforms for Welch ($b=2,\delta=1$), Niho 1 ($b=4,\delta=1$),
  Niho 2 ($b=4,\delta=3$), Dobbertin ($b=5,\delta=0$), order-8 Teichmüller,
  Laurent-coupled trilinear centers, Gold, general coprime Kasami (up to 59
  qubits), and dense multiplicative rational-pullback exponents
  $d \equiv (2^h+3)(2^h+1)^{-1}$; Welch 2-term mod-4 signed evaluation and
  zero-slack 1-bit ($J = h+1$) Born sampling; exact Dobbertin Born sampling
  across all cosets ($|E_a| \le 4$, $\mathbb{E} \le 5$ proposals); bit-for-bit
  matches against zero-RAM C++17 `-O3` direct summation for Welch at $n = 25,
  27$ and multiplicative covariance at $n = 31$.
- **Pauli-orbit resource separations & controls (Proposition 2, Theorem 3):**
  exact exhaustive stabilizer-fidelity enumeration on small widths (including
  the 3-qubit `CCZ` exception $F_{\mathrm{stab}} = 9/16$ and single-center
  $rn \ge 2$ equality $F_{\mathrm{stab}} = 2^{-n}$), certified
  $\sigma$-polynomial polar rank $\ge n - 5$ for Welch and Kasami-13 (with
  exact sharpness witnesses attaining $n - 5$), unified $\eta(\psi)$
  certificates using the exact $4^k$-Pauli purity ceiling for optimal-cut and
  balanced-cut exact/approximate MPS, marginal trace distance, and
  approximate/border Gaussian rank (including the fixed-degree $x^7$ baseline
  and uniform order-8 Teichmüller bound $\eta \le (4d-2)^2 2^{-n}$),
  circulant grid-minor widths $R(\Delta)$, and exact parity-code controls.
- **Blind recovery, continuation & boundaries (Theorem 4):** the $\mathbb{F}_4$
  trace-zero Laurent witness regression (`A(0) = 7/16`), coherent
  $2^{O(k+h)}\operatorname{poly}(W)$ marked-gate & suffix-$H$ continuation with
  exact $\mathbb{Q}(\zeta_8)$ Parseval unitarity and hard $\mathrm{TV} \le
  2^{-B}$ cutoffs, blind wire-permutation recovery, deterministic full global
  $\mathrm{GL}(W,\mathbb{F}_2)$ pure-core recovery through $W = 28$ qubits
  ($>1{,}600$ physical `CCZ` gates in $<0.5\;\mathrm{s}$), and negative
  controls.

## Nearly-linear Welch benchmarks ($n = 11\text{--}10{,}000{,}001$)

The Gen‑4 scaling series uses up to 64 CPU cores of a single AMD EPYC 9755 node (`cn-x-1`, job 22252434), independently cross-checked bit for bit across all 23 cells on AMD EPYC 7763 (`cn-gpu10`). The direct comparison enumerates every field element on one EPYC 7F72 core through 51 qubits. The record includes the full scaling sweep, the ten-million-qubit draw and its proposal count, node and job identifiers, binary SHA-256 hashes, and the single-core controls: [`benchmarks/welch_v11.json`](benchmarks/welch_v11.json).

## Extended Welch polynomial-regime benchmark ($n = 5\text{--}61$)

To reproduce the extended Welch scaling sweep ($n = 5, 7, \dots, 61$, verified
bit-for-bit against zero-RAM C++17 `-O3` brute force through $n = 31$ and
extended via AB spectrum and multiplicative covariance through $n = 61$,
$2.31 \times 10^{18}$ field elements, curve genus $536{,}870{,}913$):

```sh
python3 benchmarks/welch_scaling.py --max-n 61 --direct-max-n 31
python3 benchmarks/make_figures.py
```

Archived verified measurements from an AMD Ryzen Threadripper 2950X are stored
in [`benchmarks/welch_scaling.json`](benchmarks/welch_scaling.json) and
[`benchmarks/matched_summary.json`](benchmarks/matched_summary.json).

## Lean 4 verification

The formalization in `lean/` uses Lean 4.32.0 with **zero external
dependencies** (no Mathlib download required):

```sh
cd lean
lake build CharacterSumProofs
lake build CharacterSumProofs.VerifyAxioms
```

The extended formalization covers 2,753 declarations across 39 modules. The Gen‑4 modules include the divided-power readout, the Frobenius block product, and certificates for the ten-million-qubit period and convolution parameters. Appendix D of the manuscript describes which hypotheses enter the machine-checked results.

## Build the paper

The manuscript uses the official APS PRX Quantum **REVTeX 4.2** class
(`revtex4-2.cls`, `apsrev4-2.bst`) with `pgfplots` and `tikz`:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error folded_carries.tex
```

## Layout

- `folded_carries/` — standalone Python 3.13 + C++17 package (`finite_field.py`,
  `elliptic.py`, `field_fourier.py`, `samplers.py`, `engine.py`,
  `native_kernel.py`, `carry_kernel.cpp`, `recovery.py`, `separation.py`).
- `verify.py` — single-command deterministic verification suite (`9,778` checks).
- `benchmarks/` — extended Welch scaling harness ($n \le 61$), archived JSON
  measurements, and `pgfplots` figure generator.
- `lean/` — zero-dependency Lean 4.32 formalization (`CharacterSumProofs`,
  `2,753` checked imported declarations across `39` modules).
- `paper/` — REVTeX 4.2 manuscript (`folded_carries.tex`), BibTeX database
  (`refs.bib`), vector figures (`figures/`), archived v1–v12 draft snapshots
  (`drafts/`), PRX Quantum popular summary (`popular_summary.txt`), and
  compiled PDF (`folded_carries.pdf`).
- `CITATION.cff` — software and article citation metadata.

## License

The Python, C++, and Lean sources, build files, benchmark archives, and
repository documentation are licensed under the MIT License; see `LICENSE`.
The TeX source, figures, bibliography, and PDF in `paper/` are licensed under
the Creative Commons Attribution 4.0 International License (CC BY 4.0); see
`paper/LICENSE`.
