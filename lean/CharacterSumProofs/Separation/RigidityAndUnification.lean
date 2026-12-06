import CharacterSumProofs.Separation.FoldedAndPerturb

namespace CharacterSumProofs.Separation
open Lean.Grind

/-!
Core v2 structural theorems:
1. Circulant grid-minor injectivity (exact lower bound driving the
   arithmetic-treewidth <=> folded-carry rigidity theorem on Z/nZ).
2. Dobbertin exponent gcd bound gcd(q^4+q^3+q^2+q-1, q^5-1) = gcd(3, q-1) <= 3
   and disjoint-mixture rejection law with total envelope C <= 5.
3. Unified Pauli-correlation (eta) bounds for stabilizer fidelity and
   approximate MPS Schmidt rank.
4. One-norm weighted coherent-continuation envelope L^2 <= M.
-/

section CirculantRigidity

/-- If every nonzero lattice vector (u, v) with n | (u + v*Δ) has max(|u|, |v|) >= R,
then the grid map (i, j) ↦ (i + j*Δ) mod n is injective on {0, ..., R-1}^2.
Hence Circ(n; 1, Δ) contains the R × R square grid as a subgraph (for R >= 2). -/
theorem circulant_grid_minor_injective (n : Nat) (Δ : Int) (R : Nat)
    (hR : ∀ u v : Int, (u ≠ 0 ∨ v ≠ 0) → ((n : Int) ∣ u + v * Δ) →
      (R : Int) ≤ u.natAbs ∨ (R : Int) ≤ v.natAbs)
    (i₁ j₁ i₂ j₂ : Nat) (hi₁ : i₁ < R) (hj₁ : j₁ < R) (hi₂ : i₂ < R) (hj₂ : j₂ < R)
    (hmod : ((i₁ : Int) + (j₁ : Int) * Δ) % (n : Int) =
            ((i₂ : Int) + (j₂ : Int) * Δ) % (n : Int)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hdiv : (n : Int) ∣ (((i₁ : Int) - (i₂ : Int)) + ((j₁ : Int) - (j₂ : Int)) * Δ) := by
    have hdiff : ((n : Int) ∣ (((i₁ : Int) + (j₁ : Int) * Δ) - ((i₂ : Int) + (j₂ : Int) * Δ))) := by
      exact Int.dvd_iff_emod_eq_zero.mpr (by
        rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod])
    have heq : (((i₁ : Int) + (j₁ : Int) * Δ) - ((i₂ : Int) + (j₂ : Int) * Δ)) =
        (((i₁ : Int) - (i₂ : Int)) + ((j₁ : Int) - (j₂ : Int)) * Δ) := by grind
    rwa [heq] at hdiff
  by_cases hzero : ((i₁ : Int) - (i₂ : Int) = 0) ∧ ((j₁ : Int) - (j₂ : Int) = 0)
  · omega
  · have hne : ((i₁ : Int) - (i₂ : Int) ≠ 0) ∨ ((j₁ : Int) - (j₂ : Int) ≠ 0) := by
      by_cases h1 : (i₁ : Int) - (i₂ : Int) = 0
      · right; intro h2; exact hzero ⟨h1, h2⟩
      · left; exact h1
    have hbound := hR ((i₁ : Int) - (i₂ : Int)) ((j₁ : Int) - (j₂ : Int)) hne hdiv
    omega

end CirculantRigidity

section DobbertinArith

/-- For q = 2^h (h >= 1), the Dobbertin exponent d = q^4 + q^3 + q^2 + q - 1
satisfies gcd(d, q^5 - 1) = gcd(3, q - 1) <= 3. -/
theorem dobbertin_gcd_eq (h : Nat) (hh : 1 ≤ h) :
    let q := 2 ^ h
    let d := q ^ 4 + q ^ 3 + q ^ 2 + q - 1
    Nat.gcd d (q ^ 5 - 1) = Nat.gcd 3 (q - 1) ∧ Nat.gcd d (q ^ 5 - 1) ≤ 3 := by
  intro q d
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    simpa [q] using this
  have hq_even : 2 ∣ q := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    exact ⟨2 ^ k, by dsimp [q]; rw [Nat.pow_succ]; omega⟩
  let R := 1 + q + q ^ 2 + q ^ 3 + q ^ 4
  have hR_ge2 : 2 ≤ R := by dsimp [R]; omega
  have hd_eq : d + 2 = R := by dsimp [d, R]; omega
  have hq5 : q ^ 5 - 1 = (q - 1) * R := by
    have h1 : (q - 1) * R + 1 = q ^ 5 := by
      dsimp [R]
      have hmul : q * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) = q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 := by
        grind
      have hsub : (q - 1) * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) + 1 * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) =
          q * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    omega
  have hR_odd : R % 2 = 1 := by
    obtain ⟨m, hm⟩ := hq_even
    dsimp [R]
    rw [hm]
    grind
  have hcop_R : Nat.Coprime d R := by
    have h1 : Nat.gcd d R = Nat.gcd d (2 + d) := by rw [← hd_eq, Nat.add_comm]
    rw [Nat.Coprime, h1, Nat.gcd_add_self_right]
    have h2 : Nat.gcd d 2 = 1 := by
      have hd_odd : d % 2 = 1 := by omega
      have hle : Nat.gcd d 2 ∣ 2 := Nat.gcd_dvd_right d 2
      have hdl : Nat.gcd d 2 ∣ d := Nat.gcd_dvd_left d 2
      have hpos : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_right d (by decide)
      have hle2 : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd (by decide) hle
      by_cases h2eq : Nat.gcd d 2 = 2
      · rw [h2eq] at hdl
        have : d % 2 = 0 := Nat.mod_eq_zero_of_dvd hdl
        omega
      · omega
    exact h2
  have hd_mod : d = (q - 1) * (q ^ 3 + 2 * q ^ 2 + 3 * q + 4) + 3 := by
    dsimp [d]
    have hsub : (q - 1) * (q ^ 3 + 2 * q ^ 2 + 3 * q + 4) + 1 * (q ^ 3 + 2 * q ^ 2 + 3 * q + 4) =
        q * (q ^ 3 + 2 * q ^ 2 + 3 * q + 4) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmul : q * (q ^ 3 + 2 * q ^ 2 + 3 * q + 4) = q ^ 4 + 2 * q ^ 3 + 3 * q ^ 2 + 4 * q := by
      grind
    omega
  have hgcd_eq : Nat.gcd d (q ^ 5 - 1) = Nat.gcd 3 (q - 1) := by
    rw [hq5, Nat.gcd_comm d ((q - 1) * R), Nat.Coprime.gcd_mul_right_cancel (q - 1) hcop_R.symm,
      Nat.gcd_comm (q - 1) d, hd_mod, Nat.gcd_mul_left_add_left]
  refine ⟨hgcd_eq, ?_⟩
  rw [hgcd_eq]
  exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 (q - 1))

end DobbertinArith

section UnifiedBounds
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

/-- Unified Pauli-correlation fidelity ceiling: if a stabilizer group list of
size 2^W contains the identity (expectation 1) and every other Pauli has
expectation <= ρ, then sum_{P ∈ S} e(P) <= 1 + (|S| - 1) * ρ. -/
theorem pauli_correlation_fidelity_sum {P : Type} (S : List P) (idP : P)
    (e : P → R) (ρ : R) (mem : idP ∈ S) (nd : S.Nodup)
    (hid : e idP = 1) (hoff : ∀ p ∈ S, p ≠ idP → e p ≤ ρ) :
    sumL S e + ρ ≤ 1 + OfNat.ofNat S.length * ρ := by
  classical
  induction S with
  | nil => cases mem
  | cons a xs ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | hmem
    · have hrest : sumL xs e ≤ OfNat.ofNat xs.length * ρ := by
        have h1 := sum_mono xs e (fun _ => ρ) (fun p hp =>
          hoff p (List.mem_cons_of_mem _ hp) (fun heq => ha (heq ▸ hp)))
        simpa only [Sum.const] using h1
      rw [sumL, hid, List.length_cons, Semiring.ofNat_succ (α := R) xs.length]
      grind
    · have ha_ne : a ≠ idP := fun h => ha (h ▸ hmem)
      have ha_le : e a ≤ ρ := hoff a List.mem_cons_self ha_ne
      have htail := ih hmem hnd (fun p hp hne => hoff p (List.mem_cons_of_mem _ hp) hne)
      rw [sumL, List.length_cons, Semiring.ofNat_succ (α := R) xs.length]
      grind

/-- Approximate MPS Schmidt-rank lower bound: any s Schmidt coefficients
capturing mass >= 1 - ε^2 of a reduced state of purity <= P satisfy
(1 - ε^2)^2 <= s * P. -/
theorem approx_mps_schmidt_lower_bound {ι : Type} (top : List ι) (lam : ι → R)
    (ε P : R) (hε : 0 ≤ 1 - ε * ε)
    (capture : 1 - ε * ε ≤ sumL top lam)
    (purity : sumL top (fun i => lam i * lam i) ≤ P) :
    (1 - ε * ε) * (1 - ε * ε) ≤ OfNat.ofNat top.length * P := by
  have hcs := dot_cauchy top (fun _ => 1) lam
  simp only [Semiring.one_mul, Sum.const, Semiring.mul_one] at hcs
  have hsq := sq_mono hε capture
  have hlen : (0 : R) ≤ OfNat.ofNat top.length := OrderedRing.ofNat_nonneg _
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left purity hlen
  grind

private theorem weighted_cauchy {J : Type} (js : List J) (r a : J → R)
    (hr : ∀ j ∈ js, 0 ≤ r j) :
    sumL js (fun j => r j * a j) * sumL js (fun j => r j * a j) ≤
      sumL js r * sumL js (fun j => r j * (a j * a j)) := by
  induction js with
  | nil => simp [sumL]
  | cons k ks ih =>
    have hk := hr k List.mem_cons_self
    have hks : ∀ j ∈ ks, 0 ≤ r j := fun j hj => hr j (List.mem_cons_of_mem _ hj)
    have htail := ih hks
    have hcross : 0 ≤ sumL ks (fun j => r k * r j * ((a k - a j) * (a k - a j))) :=
      sum_nonneg ks _ (fun j hj =>
        OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hk (hks j hj)) (sq_nonneg _))
    have hid : (fun j => r k * r j * ((a k - a j) * (a k - a j))) =
        fun j => (r k * (a k * a k)) * r j + r k * (r j * (a j * a j)) +
          (-(2 * (r k * a k))) * (r j * a j) := by
      funext j; grind
    rw [hid, Sum.add, Sum.add, Sum.mul, Sum.mul, Sum.mul] at hcross
    simp only [sumL]; grind

/-- Weighted one-norm coherent-continuation envelope: if |b_j| <= r_j (r_j >= 0),
then |sum_j b_j A_j|^2 <= (sum_j r_j) * sum_j r_j |A_j|^2. -/
theorem l1_weighted_perturbation_envelope {J : Type} (js : List J)
    (b A : J → R × R) (r a : J → R)
    (hr : ∀ j ∈ js, 0 ≤ r j) (ha : ∀ j ∈ js, 0 ≤ a j)
    (hb : ∀ j ∈ js, normSq (b j) ≤ r j * r j)
    (hA : ∀ j ∈ js, normSq (A j) ≤ a j * a j) :
    normSq (coherent js b A) ≤ sumL js r * sumL js (fun j => r j * (a j * a j)) := by
  have htri : normSq (coherent js b A) ≤
      sumL js (fun j => r j * a j) * sumL js (fun j => r j * a j) := by
    apply complex_sum_bound js (fun j => cmul (b j) (A j)) (fun j => r j * a j)
    · intro j hj; exact OrderedRing.mul_nonneg (hr j hj) (ha j hj)
    · intro j hj
      rw [normSq_mul]
      have h1 := OrderedRing.mul_le_mul_of_nonneg_right (hb j hj) (normSq_nonneg (A j))
      have h2 := OrderedRing.mul_le_mul_of_nonneg_left (hA j hj) (sq_nonneg (r j))
      grind
  exact Std.IsPreorder.le_trans _ _ _ htri (weighted_cauchy js r a hr)

/-- For any branch-norm vector with sum r_j^2 = 1, the one-norm envelope L^2
is at most the branch count M = js.length. -/
theorem l1_envelope_le_branch_count {J : Type} (js : List J) (r : J → R)
    (unit : sumL js (fun j => r j * r j) = 1) :
    sumL js r * sumL js r ≤ OfNat.ofNat js.length := by
  have h := dot_cauchy js (fun _ => 1) r
  simp only [Semiring.one_mul, Sum.const, Semiring.mul_one, unit] at h
  exact h

/-- Exact 4^k-Pauli subsystem purity ceiling: on a k-qubit subsystem A,
Pauli orthogonality gives 2^k Tr(rho_A^2) = sum_{P in S} <P_A ⊗ I>^2 <= 1 + (4^k - 1) eta. -/
theorem pauli_subsystem_purity_bound {P : Type} (S : List P) (idP : P)
    (e : P → R) (k : Nat) (purity η : R)
    (card : S.length = 4 ^ k) (mem : idP ∈ S) (nd : S.Nodup)
    (hid : e idP = 1) (off : ∀ p ∈ S, p ≠ idP → e p * e p ≤ η)
    (parseval : (2 : R) ^ k * purity = sumL S (fun p => e p * e p)) :
    (2 : R) ^ k * purity ≤ 1 + ((4 : R) ^ k - 1) * η := by
  have hpow : ∀ m : Nat, (OfNat.ofNat (4 ^ m) : R) = (4 : R) ^ m := by
    intro m
    induction m with
    | zero => rw [Nat.pow_zero, Semiring.pow_zero]
    | succ m ih => rw [Nat.pow_succ, Semiring.ofNat_mul, ih, Semiring.pow_succ]
  have hid2 : e idP * e idP = 1 := by rw [hid, Semiring.one_mul]
  have hsum := pauli_correlation_fidelity_sum S idP (fun p => e p * e p) η mem nd hid2 off
  rw [← parseval, card, hpow k] at hsum
  grind

/-- Corrected 4^k-Pauli approximate MPS Schmidt-rank lower bound across a k-qubit cut:
2^k (1 - ε^2)^2 <= s * (1 + (4^k - 1) η). -/
theorem pauli_approx_mps_lower_bound {ι : Type} (top : List ι) (lam : ι → R)
    (k : Nat) (ε purity η : R) (hε : 0 ≤ 1 - ε * ε)
    (capture : 1 - ε * ε ≤ sumL top lam)
    (topSq : sumL top (fun i => lam i * lam i) ≤ purity)
    (cap : (2 : R) ^ k * purity ≤ 1 + ((4 : R) ^ k - 1) * η) :
    (2 : R) ^ k * ((1 - ε * ε) * (1 - ε * ε)) ≤
      OfNat.ofNat top.length * (1 + ((4 : R) ^ k - 1) * η) := by
  have hsch := approx_mps_schmidt_lower_bound top lam ε purity hε capture topSq
  have h2k : (0 : R) ≤ (2 : R) ^ k := pow_nn (show (0 : R) ≤ (2 : R) by grind) k
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hsch h2k
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left cap (OrderedRing.ofNat_nonneg top.length)
  grind

end UnifiedBounds

section DobbertinRejection
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K]
open scoped Classical

/-- Disjoint-mixture Dobbertin exact rejection law:
isolating an exceptional set E with total mass P_exc <= 1 and bounding regular
outputs by 4/N yields an unnormalized envelope Q_0 >= P with total mass C <= 5,
normalized proposal Q = Q_0 / C satisfying P <= C * Q, and exact acceptance
probability 1/C >= 1/5 (expected <= 5 proposals). -/
theorem dobbertin_disjoint_rejection_law {Y : Type} (ys : List Y)
    (P : Y → K) (exc : Y → Bool) (N invN invC : K)
    (hN_len : OfNat.ofNat ys.length = N)
    (hN_inv : N * invN = 1) (hinvN_nn : 0 ≤ invN)
    (pnn : ∀ y, 0 ≤ P y) (unit : sumL ys P = 1)
    (reg_bound : ∀ y, exc y = false → P y ≤ 4 * invN)
    (C : K)
    (hC_def : C = sumL ys (fun y => if exc y then P y else 4 * invN))
    (hC_inv : C * invC = 1) (hinvC_nn : 0 ≤ invC) :
    let Q := fun y => invC * (if exc y then P y else 4 * invN)
    C ≤ 5 ∧
    sumL ys Q = 1 ∧
    (∀ y, 0 ≤ acceptCoin invC (P y) (Q y) ∧ acceptCoin invC (P y) (Q y) ≤ 1 ∧
      Q y * acceptCoin invC (P y) (Q y) = invC * P y) ∧
    sumL ys (fun y => Q y * acceptCoin invC (P y) (Q y)) = invC := by
  intro Q
  have hC_le5 : C ≤ 5 := by
    have hpt : ∀ y ∈ ys, (if exc y then P y else 4 * invN) ≤ P y + 4 * invN := by
      intro y _
      have hp := pnn y
      cases exc y <;> simp <;> grind
    have hsum := sum_mono ys _ _ hpt
    rw [Sum.add, unit, Sum.const, hN_len] at hsum
    have h4 : N * (4 * invN) = 4 := by
      have : N * (4 * invN) = 4 * (N * invN) := by grind
      rw [this, hN_inv]; grind
    rw [h4] at hsum
    rw [hC_def]; grind
  have hQ_sum : sumL ys Q = 1 := by
    dsimp only [Q]
    rw [Sum.mul, ← hC_def]
    grind
  have hQ_nn : ∀ y, 0 ≤ Q y := by
    intro y; dsimp only [Q]
    apply OrderedRing.mul_nonneg hinvC_nn
    cases exc y <;> simp
    · grind
    · exact pnn y
  have henv : ∀ y, P y ≤ C * Q y := by
    intro y; dsimp only [Q]
    have heq : C * (invC * (if exc y then P y else 4 * invN)) =
        (C * invC) * (if exc y then P y else 4 * invN) := by grind
    rw [heq, hC_inv, Semiring.one_mul]
    cases h : exc y
    · simp; exact reg_bound y h
    · simp
  have hrej := rejection_accepted_mass ys P Q C invC hC_inv hinvC_nn pnn hQ_nn henv unit
  exact ⟨hC_le5, hQ_sum, hrej.1, hrej.2⟩

end DobbertinRejection

/-- On one output, two identity branches with opposite normalized weights cancel:
normalized coefficients and normalized branches alone do not prevent zero output
without combined-state normalization on the input. -/
theorem cancelling_branches :
    let b : Bool → Rat × Rat := fun j => if j then (-1 / 2, -1 / 2) else (1 / 2, 1 / 2)
    let a : Bool → Rat × Rat := fun _ => (1, 0)
    sumL [false, true] (fun j => normSq (b j)) = 1 ∧
    (∀ j, normSq (a j) = 1) ∧ normSq (coherent [false, true] b a) = 0 := by
  dsimp [sumL, normSq, coherent, cmul]
  constructor <;> grind

end CharacterSumProofs.Separation
