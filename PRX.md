# Meeting the *PRX Quantum* Acceptance Criteria

A practical guide for designing, positioning, and auditing manuscripts targeting *PRX Quantum*. Whereas [`FIVE-PILLARS.md`](FIVE-PILLARS.md) sets the universal standard for scholarly realization (so a paper never fails on focus, rigor, or craft), this guide addresses *PRX Quantum*'s editorial bar: making unmistakably clear **why the work belongs in a flagship multidisciplinary quantum journal**.

> **Official *PRX Quantum* Criteria:** Submitted manuscripts should demonstrate exceptional achievements according to at least one of the following criteria:
> 1. **Exceptional advance:** pushing the field of quantum science and technology in a new and consequential direction.
> 2. **Exceptional connection:** linking different area(s) within quantum science and technology, or between the field and other scientific disciplines.
> 3. **Exceptional capabilities:** in engineering, computational concepts, techniques, materials, or methodologies allowing to solve major challenges in the topical area(s) of the journal.
> 4. **Exceptional insight:** addressing a timely topic of high impact and interest across the multidisciplinary quantum science and technology community.

A paper does not need to stretch to claim all four; **owning one or two with irrefutable evidence**—while naturally supporting the others—is far stronger than asserting all four vaguely.

---

## 1. Exceptional Advance
*Pushing the field of quantum science and technology in a new and consequential direction.*

### What editors and referees look for
- A genuinely **new conceptual or algorithmic paradigm** rather than an incremental constant-factor tweak to an existing method.
- Elimination of an open loophole or shift in where the field believes a fundamental boundary lies (e.g., classical simulability vs. quantum advantage, resource sufficiency vs. necessity).
- Clear **generality and extensibility**: a principle others can build on, not an isolated trick for a single contrived circuit.

### How we accomplish it
1. **Name and isolate the new principle early.** Introduce the core mechanism concretely in the abstract and first page (e.g., *folded 2-adic cyclic carries* governed by arithmetic constraint width rather than degree, genus, or physical state representations).
2. **Close a named loophole cleanly.** Contrast directly against the sharpest existing paradigm (e.g., eliminating the *physical MPS* loophole of code-compiled circuits by proving ordering-independent exponential physical MPS bond dimension alongside exponential magic and non-Gaussianity).
3. **Include a minimal baseline to isolate the genuine leap.** Show what simpler methods already achieve (e.g., fixed-degree $\operatorname{Tr}(ax^7)$) so the referee sees precisely what the new direction unlocks that elementary methods cannot.
4. **Delineate sharp boundaries and open directions.** Prove *where* the new method stops (e.g., rigidity theorems, generic random-circuit obstructions, perturbation thresholds) so the advance reads as a mature research direction rather than an unbounded claim.

### Pitfalls to avoid
- Calling an optimization of a known heuristic an "advance" without a structural or asymptotic separation.
- Hiding the new principle behind abstract jargon or burying it behind secondary extensions.

---

## 2. Exceptional Connection
*Linking different area(s) within quantum science and technology, or between the field and other scientific disciplines.*

### What editors and referees look for
- A **load-bearing two-way or nontrivial translation** between fields—not a superficial metaphor or cosmetic relabeling.
- Techniques from another discipline (number theory, algebraic geometry, coding theory, tensor algebras, formal verification, optimization) that resolve a concrete quantum problem—and ideally feed back a new viewpoint or algorithm to the donor field.
- Prose readable by **both** sides of the bridge without assuming specialist folklore from either.

### How we accomplish it
1. **Make the dictionary explicit and exact.** Spell out the mathematical map between quantum objects and external-discipline invariants (e.g., IQP amplitudes $\leftrightarrow$ Artin–Schreier Walsh sums; stabilizer/MPS/Gaussian barriers $\leftrightarrow$ a single Pauli-correlation invariant $\eta(\psi)$; blind circuit de-obfuscation $\leftrightarrow$ tensor centroid algebras and Witt splitting).
2. **Respect and credit both literatures rigorously.** Cite foundational and concurrent work on *both* sides of the bridge (e.g., finite-field/coding-theory results alongside quantum simulation and obfuscated-IQP literature), making the prior-art delta explicit for specialists from each community.
3. **Deliver concrete value across the bridge, not just analogies.** Ensure the imported machinery actually produces a new theorem, exact algorithm, or quantitative bound in the target domain (e.g., lifting Hollmann–Xiang carry floors to exact signed per-input evaluation and exact Born sampling, or combining Kölsch's elliptic-curve spectral bound with exceptional-frequency isolation).
4. **Include a visual bridge figure.** A single clear schematic (such as unfolding vs. folding the Frobenius circle onto a twisted cylinder) lets a multidisciplinary reader grasp the cross-field link in thirty seconds.

### Pitfalls to avoid
- "Buzzword bridging"—invoking exotic math without proving it yields capability unavailable to standard quantum tools.
- Writing only for one community so the other side finds the setup impenetrable or under-cited.

---

## 3. Exceptional Capabilities
*In engineering, computational concepts, techniques, materials, or methodologies allowing to solve major challenges in the topical area(s) of the journal.*

### What editors and referees look for
- A **qualitative jump in solvable scale, exactness, or certifiability** over the best general-purpose alternatives.
- **Honest, reproducible, head-to-head benchmarks** that separate setup, query, sampling, and exact vs. extrapolated regimes—including transparent disclosure of crossovers and regimes where baselines win.
- **Self-contained auditability**: explicit algorithms/recurrences in the paper plus a clean, reproducible code/verification artifact.

### How we accomplish it
1. **Demonstrate a regime unreachable by standard simulators.** Push exact computation far past brute-force and general-purpose simulator walls (e.g., exact signed Welch amplitudes and zero-slack Born samples at $n = 61$, $2.31 \times 10^{18}$ field elements and genus $5.37 \times 10^8$, in fractions of a second where streaming C++17 brute force needs centuries and stabilizer/Gaussian/MPS simulators hit caps).
2. **Report disciplined, apples-to-apples benchmarks.** Match hardware, single-threaded budgets, and compilation flags; separate cold setup from warm queries; verify bit-for-bit against an independent exact oracle as far as physically feasible ($n \le 31$), and label higher-$n$ checks honestly as consistency tests rather than independent proof.
3. **Publish the explicit algorithm in the manuscript.** Provide the exact recurrence or compact pseudocode and full complexity accounting directly in the paper so referees can audit the capability without reverse-engineering source code.
4. **Ship a zero-friction reproducibility & verification artifact.** Pair standalone deterministic test suites (`verify.py`) and machine-checked proof libraries (e.g., zero-dependency Lean 4 with explicit transitive axiom audits and honest coverage tiers) with archived benchmark datasets.

### Pitfalls to avoid
- Comparing compiled C++ against naive Python, or hiding setup overhead inside "per-query" plots.
- Omitting negative controls or regimes where standard methods (e.g., dense FWHT at small $n$) are faster.
- Relying on unverified numerical claims or silent edge-case bugs in released code.

---

## 4. Exceptional Insight
*Addressing a timely topic of high impact and interest across the multidisciplinary quantum science and technology community.*

### What editors and referees look for
- A **sharper conceptual explanation of a timely, actively debated question** (e.g., what actually governs classical simulability when entanglement, magic, and non-Gaussianity are all large?).
- Unification of phenomena previously treated separately, or crisp counterexamples that expose where prevailing intuition breaks.
- Broad intelligibility across theorists and experimentalists—reflected clearly in the introduction, discussion, and *PRX Quantum* **Popular Summary**.

### How we accomplish it
1. **Unify disparate barriers under one transparent invariant.** Show *why* multiple seemingly separate obstructions arise from a common mechanism (e.g., a single nonidentity Pauli-correlation bound $\eta(\psi) \le 2^{-cW}$ driving stabilizer extent, maximum physical MPS bond dimension, and approximate/border fermionic-Gaussian rank simultaneously).
2. **Use sharp counterexamples to illuminate boundaries.** Show explicitly *why* a seemingly natural statement fails without a hypothesis—e.g., a two-copy product or single-CZ two-center bridge separating *maximum MPS bond dimension in every ordering* from *every balanced cut*, or parity-only $T$-codes separating *absence of Weil cancellation* from *sampling hardness*.
3. **Engage the active research zeitgeist directly.** Explicitly situate the insight relative to current debates and very recent papers (e.g., code-compiled simulable circuits, robust fermionic-Gaussian rank bounds, obfuscated IQP, and recent finite-field spectral breakthroughs).
4. **Write a crisp Popular Summary and focused Abstract.** Communicate the central question, core surprise, and takeaway in plain, non-specialist language without jargon or hype, so editors and cross-disciplinary readers grasp the insight immediately.

### Pitfalls to avoid
- Presenting a catalog of technical theorems without answering *"what does this teach the quantum community?"*
- Overstating a counterexample or unification beyond what the mathematics rigorously supports.

---

## Mapping *PRX Quantum* Criteria to the Five Pillars

| *PRX Quantum* Criterion | Primary Pillar(s) That Make It Defensible | Concrete Deliverable in the Paper |
|---|---|---|
| **Exceptional advance** | Singular Focus + Clear Significance + Clear Novelty | Named mechanism, minimal baseline contrast, sharp scope & boundary theorems |
| **Exceptional connection** | Clear Novelty + Singular Focus | Explicit cross-field dictionary, schematic figure, balanced citations to both fields |
| **Exceptional capabilities** | Explicit Substantiation + Meticulous Construction | Explicit DP/algorithm recurrence, exact-vs-extrapolated benchmarks, reproducible verifier & Lean audit |
| **Exceptional insight** | Clear Significance + Explicit Substantiation | Unifying proposition, illuminating counterexamples, timely prior-art framing, crisp Popular Summary |

---

## Pre-Submission *PRX Quantum* Checklist

- [ ] **Title & Abstract (~150–200 words):** Lead with the concrete mechanism and quantum-information payoff; zero overclaims, zero laundry-list sprawl.
- [ ] **Cover letter (1 page):** Explicitly identify the **1–2 primary *PRX Quantum* criteria** the manuscript fulfills, cite the exact theorem/figure/benchmark proving each, and explain why the result matters across quantum subfields.
- [ ] **Popular Summary (~150–250 words):** Plain-English summary explaining the problem, core surprise, and significance for the broader physics community (stored in `paper/popular_summary.txt`).
- [ ] **Prior-art & zeitgeist positioning:** Dedicated concise paragraph crediting recent work across *all* connected communities and stating the exact prior-art delta.
- [ ] **Self-contained auditability:** Explicit algorithm/recurrence, complete proofs (with edge cases and sharp counterexamples), honest coverage tiers for any formalization, and reproducible verification/benchmark scripts.
- [ ] **Five-Pillar pass complete:** Zero unresolved issues under [`FIVE-PILLARS.md`](FIVE-PILLARS.md).
