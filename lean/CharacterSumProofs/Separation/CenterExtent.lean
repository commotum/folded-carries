import CharacterSumProofs.Separation.CenterExtent.CCZ
import CharacterSumProofs.Separation.CenterExtent.Readout
import CharacterSumProofs.Separation.CenterExtent.Slices

namespace CharacterSumProofs.Separation
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

/-- n center wires, 2k leaf wires, and 2^j equiprobable center outcomes.
weight is the projected norm including the target and test center factors. -/
structure CenterSlice (J R : Type) [CommRing R] [LE R] (q : R) (n k : Nat) where
  outcomes : List J
  distinct : outcomes.Nodup
  j : Nat
  card : outcomes.length=2^j
  supportDim : j ≤ n
  centerDim : n ≤ k
  positive : 0 < n
  s : J → Nat
  cap : ∀ z∈outcomes, s z ≤ k+k
  pair : ∀ z∈outcomes, ∀ w∈outcomes, z≠w → s z+s w ≤ k+k
  weight : J → R
  nn : ∀ z∈outcomes, 0 ≤ weight z
  projection : ∀ z∈outcomes, ((2:R)^k*q^j*q^n)*weight z ≤ q^(s z)


/-- Build the slice record from unsigned subgroup data and signed Pauli
readouts. The intersections supply the dimension constraints used by the
two-center theorem. -/
def CenterSlice.ofTableau {K : Type} [Field K] {r n k j : Nat}
    (labels : List (LeafPauli K r)) (uniqueLabels : labels.Nodup)
    (closed : ∀ a∈labels, ∀ b∈labels, a.plus b∈labels) (capacity : labels.length ≤ 2^(k+k))
    (zs : List K) (uniqueZ : zs.Nodup) (card : zs.length=2^j) (jle : j≤n) (nle : n≤k) (pos : 0<n)
    (s : K → Nat) (dim : ∀ z∈zs, (LeafPauli.common labels z).length=2^(s z))
    (weight : K → R) (nn : ∀ z∈zs, 0 ≤ weight z) (q : R) (hq : 0 ≤ q) (sq : q*q=2)
    (signs : K → LeafPauli K r → R) (unit : ∀ z a, signs z a≤1)
    (readout : ∀ z∈zs, let a := (2:R)^k*q^j*q^n*weight z
       a*a ≤ sumL (LeafPauli.common labels z) (signs z)) : CenterSlice K R q n k where
  outcomes := zs
  distinct := uniqueZ
  j := j
  card := card
  supportDim := jle
  centerDim := nle
  positive := pos
  s := s
  cap z hz := by
    have h : (LeafPauli.common labels z).length ≤ labels.length := List.length_filter_le ..
    rw [dim z hz] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans h capacity)
  pair z hz w hw ne := by
    have h := LeafPauli.common_card_product labels uniqueLabels closed z w ne
    rw [dim z hz,dim w hw,← Nat.pow_add] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans h capacity)
  weight := weight
  nn := nn
  projection z hz := by
    apply le_of_sq_le (pow_nn hq _)
    have h := sum_mono (LeafPauli.common labels z) (signs z) (fun _ => 1) (fun a _ => unit z a)
    rw [Sum.const,Semiring.mul_one,dim z hz,cast_two_pow] at h
    rw [← CommSemiring.mul_pow,sq]
    exact Std.IsPreorder.le_trans _ _ _ (readout z hz) h

/-- The amplitude ceiling C is defined without division, including C=3/4
for one CCZ. Squaring gives the fidelity ceiling. -/
def CenterCeiling (q C : R) (n k : Nat) := if k=1 then 4*C=3 else q^n*C=1

theorem center_amplitude_ceiling {J : Type} {q C : R} {n k : Nat} (S : CenterSlice J R q n k)
    (hq : 0 ≤ q) (root : q*q=2) (ceiling : CenterCeiling q C n k) :
    sumL S.outcomes S.weight ≤ C := by
  have q1 : 1 ≤ q := le_of_sq_le hq (by grind)
  have pos (d : Nat) : 1 ≤ q^d := by
    have h := pow_mono_exp q1 (Nat.zero_le d); rwa [Semiring.pow_zero] at h
  have square (d : Nat) : q^d*q^d=(2:R)^d := by rw [← CommSemiring.mul_pow,root]
  have hn := S.centerDim; have h0 := S.positive; have hj := S.supportDim
  let ws := sumL S.outcomes S.weight
  let ts := sumL S.outcomes (fun z => q^(S.s z))
  have total : ((2:R)^k*q^S.j*q^n)*ws ≤ ts := by
    rw [show ((2:R)^k*q^S.j*q^n)*ws=sumL S.outcomes (fun z => ((2:R)^k*q^S.j*q^n)*S.weight z)
      from (Sum.mul ..).symm]
    exact sum_mono _ _ _ S.projection
  by_cases small : k=1
  · have n1 : n=1 := by omega
    rw [CenterCeiling,if_pos small] at ceiling
    subst k; subst n
    simp only [Semiring.pow_one] at total
    have cap (z) (hz : z∈S.outcomes) : q^(S.s z) ≤ 2 := by
      have h := pow_mono_exp q1 (S.cap z hz); simpa only [show 1+1=2 by decide,Semiring.pow_two,root] using h
    by_cases j0 : S.j=0
    · have t := sum_mono S.outcomes (fun z => q^(S.s z)) (fun _ => 2) cap
      rw [Sum.const,S.card,j0,Nat.pow_zero,Semiring.one_mul] at t
      rw [j0,Semiring.pow_zero,Semiring.mul_one] at total
      have four : (4:R) ≤ 3*q := by
        apply le_of_sq_le (by grind)
        have := congrArg ((9:R)*·) root; grind
      apply Classical.byContradiction; intro bad
      have p := OrderedRing.mul_lt_mul_of_pos_left (show C < ws by grind) (show 0<2*q by grind)
      change ts ≤ 2 at t
      have e := congrArg (q*·) ceiling; grind
    · have j1 : S.j=1 := by omega
      have card : S.outcomes.length=2 := by rw [S.card,j1]
      have t : ts ≤ 3 := ccz_slice_bound _ S.distinct card _ q (by grind) root cap (by
        intro z hz w hw ne
        have h := pow_mono_exp q1 (S.pair z hz w hw ne)
        rw [Semiring.pow_add] at h; simpa only [show 1+1=2 by decide,Semiring.pow_two,root] using h)
      rw [j1,Semiring.pow_one] at total
      have e : 2*q*q=4 := by grind
      rw [e] at total
      change ws ≤ C; grind
  · have big : 2 ≤ k := by omega
    rw [CenterCeiling,if_neg small] at ceiling
    have t := center_slice_sum_bound S.outcomes S.distinct S.s k S.j big (by omega) S.card S.cap S.pair q hq root
    let scale := (2:R)^k*q^S.j
    have p2 : 1 ≤ (2:R)^k := by
      have h := pow_mono_exp (show (1:R) ≤ 2 by grind) (Nat.zero_le k); rwa [Semiring.pow_zero] at h
    have spos : 0 < scale := OrderedRing.mul_pos (by grind) (by have := pos S.j; grind)
    have tcap : ts ≤ scale := by
      apply le_of_sq_le (by grind); change ts*ts ≤ _ at t
      rw [← square S.j] at t; dsimp only [scale]; grind
    apply Classical.byContradiction; intro bad
    have high := OrderedRing.mul_lt_mul_of_pos_left (show C < ws by grind)
       (OrderedRing.mul_pos spos (show 0 < q^n by have := pos n; grind))
    have eq := congrArg (scale*·) ceiling
    change (scale*q^n)*ws ≤ ts at total
    grind

theorem two_center_fidelity_product {J L : Type} {q C₁ C₂ : R} {n₁ k₁ n₂ k₂ : Nat}
    (S : CenterSlice J R q n₁ k₁) (T : J → CenterSlice L R q n₂ k₂)
    (phase : J → L → R × R) (unit : ∀ z w, normSq (phase z w)=1)
    (hq : 0 ≤ q) (root : q*q=2) (c₁ : CenterCeiling q C₁ n₁ k₁)
    (c₂ : CenterCeiling q C₂ n₂ k₂) (nn₂ : 0 ≤ C₂) :
    let inner := fun z => complexSum (T z).outcomes (fun w => cmul ((T z).weight w,0) (phase z w))
    normSq (complexSum S.outcomes (fun z => cmul (S.weight z,0) (inner z))) ≤
      (C₁*C₁)*(C₂*C₂) := by
  intro inner
  have bound (z) : normSq (inner z) ≤ C₂*C₂ := by
    have h := complex_sum_bound (T z).outcomes (fun w => cmul ((T z).weight w,0) (phase z w)) (T z).weight
      (T z).nn (by intro w _; rw [normSq_mul,unit,Semiring.mul_one]; dsimp only [normSq]; grind)
    exact Std.IsPreorder.le_trans _ _ _ h (sq_mono (sum_nonneg _ _ (T z).nn)
      (center_amplitude_ceiling (T z) hq root c₂))
  have one (v : R × R) : cmul (1,0) v=v := by apply Prod.ext <;> dsimp [cmul] <;> grind
  have h := two_center_bridged_overlap S.outcomes S.weight (fun _ => (1,0)) inner C₁ C₂ S.nn
    (center_amplitude_ceiling S hq root c₁) (by intro _; dsimp [normSq]; grind)
    (fun z _ => bound z) nn₂
  simpa only [one] using h

end CharacterSumProofs.Separation
