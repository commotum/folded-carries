# folded-carries

Standalone reproducibility artifact, Lean 4 formalization, benchmark suite, and
PRX Quantum REVTeX 4.2 manuscript for
[*Folded 2-Adic Cyclic Carries: Polynomial-Time Exponential Sums Beyond Curve
Genus, Simultaneous Quantum Resource Separations, and Blind Algebraic
Recovery*](paper/folded_carries.pdf).

This repository contains the paper, a zero-dependency Python 3.13 + optional
C++17 `-O3` implementation of the folded-carry evaluator, exact Born samplers,
blind permutation and global-$\mathrm{GL}(W,\mathbb{F}_2)$ recovery routines,
and resource-separation certificates, together with a zero-dependency Lean 4.32
formalization of all core theorems.

## Python verification

Python 3.13 or later is required, using only the Python standard library (a
C++17 compiler is used automatically if present to accelerate the native
folded-carry kernel and direct brute-force oracle, with a pure-Python fallback).

```sh
python3 verify.py
```

A successful run ends with:

```text
[PASS] Theorem 1 (folded carries & pullbacks): 6104 exact checks in ...
[PASS] Theorem 2 (triple resource separation & controls): 29 exact checks in ...
[PASS] Theorem 3 (trace-zero, perturbation, perm, global GL): 1959 exact checks in ...
PASS all: 8092 deterministic checks in ...
```

Pass `--full` to run the exhaustive $6! = 720$ wire-permutation sweep and full
$n = 10$ Dobbertin / $n = 11$ Niho-2 spectral checks:

```sh
python3 verify.py --full
```

The verifier checks:

- **Theorem 1 (Folded 2-adic cyclic carries & pullbacks):** exhaustive signed
  Walsh spectra against exact dense Walsh–Hadamard transforms for Welch
  ($b=2,\delta=1$), Niho 1 ($b=4,\delta=1$), Niho 2 ($b=4,\delta=3$),
  Dobbertin ($b=5,\delta=0$), order-8 Teichmüller, Laurent-coupled trilinear
  centers, Gold, and general Kasami (up to 59 qubits), plus bit-for-bit matches
  against streaming zero-RAM C++17 `-O3` brute-force summation for Welch at
  $n = 25, 27$ and exact multiplicative covariance & AB Born sampling at
  $n = 31$.
- **Theorem 2 (Simultaneous triple resource separation & controls):** exact
  exhaustive stabilizer-fidelity enumeration on small widths (including the
  3-qubit `CCZ` exception $F_{\mathrm{stab}} = 9/16$ and single-center $rn \ge 2$
  equality $F_{\mathrm{stab}} = 2^{-n}$), certified $\sigma$-polynomial polar
  rank $\ge n - 5$ for Welch and Kasami, simultaneous exponential lower bounds
  on stabilizer extent, physical MPS bond dimension, and approximate
  fermionic-Gaussian rank, and exact parity-code controls.
- **Theorem 3 (Blind recovery, marked-gate continuation, and boundaries):** the
  $\mathbb{F}_4$ trace-zero Laurent witness regression (`A(0) = 7/16`), unified
  $2^{O(k)}\operatorname{poly}(W)$ marked-gate & suffix-$H$ continuation with
  exact $\mathbb{Q}(\zeta_8)$ Parseval unitarity and hard $\mathrm{TV} \le 2^{-B}$
  cutoffs, blind wire-permutation recovery, deterministic full global
  $\mathrm{GL}(W,\mathbb{F}_2)$ pure-core recovery through $W = 28$ qubits
  ($>1{,}600$ physical `CCZ` gates in $<0.5\;\mathrm{s}$), and negative
  controls.

## Extended Welch polynomial-regime benchmark

To reproduce the extended Welch scaling sweep ($n = 5, 7, \dots, 41$, with
exact streaming zero-RAM C++17 `-O3` brute-force verification through $n = 31$
and post-enumeration polynomial-regime timings through $n = 41$, $2.20 \times
10^{12}$ field elements, Artin–Schreier curve genus $524{,}289$):

```sh
python3 benchmarks/welch_scaling.py --max-n 41 --direct-max-n 31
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

A clean build completes in ~11 seconds (29 Lake jobs) and audits **1,689
declarations across 25 modules** with zero `sorry`, `admit`, `axiom`,
`native_decide`, or `unsafe` usages, depending strictly on the standard Lean
kernel axioms `[propext, Classical.choice, Quot.sound]`.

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
- `verify.py` — single-command deterministic verification suite.
- `benchmarks/` — extended Welch scaling harness, archived JSON measurements,
  and `pgfplots` figure generator.
- `lean/` — zero-dependency Lean 4.32 formalization (`CharacterSumProofs`).
- `paper/` — REVTeX 4.2 manuscript (`folded_carries.tex`), BibTeX database
  (`refs.bib`), vector figures (`figures/`), PRX Quantum popular summary
  (`popular_summary.txt`), and compiled PDF (`folded_carries.pdf`).
- `CITATION.cff` — software and article citation metadata.

## License

The Python, C++, and Lean sources, build files, benchmark archives, and
repository documentation are licensed under the MIT License; see `LICENSE`.
The TeX source, figures, bibliography, and PDF in `paper/` are licensed under
the Creative Commons Attribution 4.0 International License (CC BY 4.0); see
`paper/LICENSE`.
