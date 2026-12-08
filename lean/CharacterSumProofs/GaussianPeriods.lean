import CharacterSumProofs.Finite
import CharacterSumProofs.GaussianSubgroup

/-! Trace in a binary Gaussian period basis. Exponents live in the actual
prime residue ring; coefficients may live in any commutative ring of
characteristic two containing the specified cyclotomic root. -/
namespace CharacterSumProofs.Gaussian
open Lean.Grind
attribute [local instance] Semiring.natCast

private theorem range_distinct (n) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij; simp; omega

def units (p : Nat) [NeZero p] : List (Fin p) := (List.finRange p).erase 0

private theorem unit_mem {p} [NeZero p] (u : Fin p) : u ∈ units p ↔ u ≠ 0 := by
  simp [units, (range_distinct p).mem_erase_iff]

def scale {p} (H : List (Fin p)) (a : Fin p) := H.map (a * ·)

def coset {p} [NeZero p] (H : List (Fin p)) (j : Nat) := scale H (2^j)

/-- A valid supplied period basis lists each nonzero exponent once. -/
def Layout {p} [NeZero p] (n : Nat) (H : List (Fin p)) : Prop :=
  ((List.finRange n).flatMap (fun j => coset H j.val)).Perm (units p)

private theorem perm_sum {α R} [CommRing R] {xs ys : List α} (perm : xs.Perm ys) (f : α → R) :
    sumL xs f = sumL ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [sumL, ih]
  | swap => simp only [sumL, AddCommMonoid.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sum_congr_mem {α R} [CommRing R] (xs : List α) (f g : α → R)
    (h : ∀ x ∈ xs, f x = g x) : sumL xs f = sumL xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumL, sumL, h x (by simp), ih (by grind)]

private theorem sum_flat {α β R} [CommRing R] (xs : List α) (g : α → List β) (f : β → R) :
    sumL (xs.flatMap g) f = sumL xs (fun i => sumL (g i) f) := by
  induction xs <;> simp [sumL, Sum.append, *]

section Scale
variable {p : Nat} [NeZero p]

private theorem scale_perm (L : List (Fin p)) (nd : L.Nodup) (a b : Fin p)
    (inv : a*b=1) (ha : ∀ x ∈ L, a*x ∈ L) (hb : ∀ x ∈ L, b*x ∈ L) : (scale L a).Perm L := by
  have cancel (x : Fin p) : b*(a*x)=x := by rw [← Semiring.mul_assoc, CommSemiring.mul_comm b a, inv, Semiring.one_mul]
  have nd' : (scale L a).Nodup := List.pairwise_map.mpr (nd.imp (by
    intro x y h he; exact h (by simpa only [cancel] using congrArg (b * ·) he)))
  apply List.perm_iff_count.mpr; intro x
  have mem : x ∈ scale L a ↔ x ∈ L := by
    constructor
    · intro hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact ha y hy
    · intro hx
      exact List.mem_map.mpr ⟨b*x,hb x hx,by rw [← Semiring.mul_assoc, inv, Semiring.one_mul]⟩
  simp only [nd.count, nd'.count, mem]

private theorem perm_units (a b : Fin p) (inv : a*b=1) : (scale (units p) a).Perm (units p) := by
  have preserves (u v : Fin p) (uv : u*v=1) (x : Fin p) (hx : x ∈ units p) : v*x ∈ units p := by
    apply (unit_mem _).mpr; intro bad
    have := congrArg (u * ·) bad
    rw [← Semiring.mul_assoc, uv, Semiring.one_mul, Semiring.mul_zero] at this
    exact (unit_mem _).mp hx this
  exact scale_perm _ ((range_distinct p).erase 0) _ _ inv
    (preserves b a (by rw [CommSemiring.mul_comm, inv])) (preserves a b inv)

private theorem disjoint_cosets {n} {H : List (Fin p)} (lay : Layout n H)
    (i j : Fin n) (x : Fin p) (hi : x ∈ coset H i.val) (hj : x ∈ coset H j.val) : i=j := by
  have nd := lay.symm.nodup ((range_distinct p).erase 0)
  have pw := List.pairwise_iff_getElem.mp (List.pairwise_flatMap.mp nd).2
  have lt_impossible (u v : Fin n) (hu : x ∈ coset H u.val) (hv : x ∈ coset H v.val)
      (lt : u.val < v.val) : False := by
    have h := pw u.val v.val (by simp) (by simp) lt
    simp only [List.getElem_finRange] at h
    exact h x hu x hv rfl
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (lt_impossible j i hj hi))
    (Nat.le_of_not_gt (lt_impossible i j hi hj))

end Scale

section Period
variable {R : Type} [CommRing R] {p : Nat} [NeZero p]

/-- The nontrivial cyclotomic component is specified by Φ_p(ζ) = 0. -/
structure Root (p : Nat) [NeZero p] (R : Type) [CommRing R] where
  z : R
  unity : z^p = 1
  cyclotomic : sumL (List.finRange p) (fun u => z^u.val) = 0

def character (Z : Root p R) (u : Fin p) : R := Z.z^u.val

private theorem character_add (Z : Root p R) (x y : Fin p) :
    character Z (x+y) = character Z x * character Z y := by
  have blocks (k : Nat) : Z.z^(p*k) = 1 := by
    induction k with
    | zero => simp [Semiring.pow_zero]
    | succ k ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Z.unity, Semiring.one_mul]
  have red (k : Nat) : Z.z^(k%p) = Z.z^k := by
    conv => rhs; rw [← Nat.mod_add_div k p, Semiring.pow_add, blocks, Semiring.mul_one]
  simp only [character, Fin.val_add, red, Semiring.pow_add]

private theorem character_sum (Z : Root p R) : sumL (units p) (character Z) = -1 := by
  have h := perm_sum (List.perm_cons_erase (List.mem_finRange (0 : Fin p))) (character Z)
  change sumL (List.finRange p) (fun u => Z.z^u.val) = Z.z^0 + sumL (units p) (character Z) at h
  rw [Z.cyclotomic, Semiring.pow_zero] at h
  grind

private theorem unit_orbit (Z : Root p R) (inverse : ∀ x : Fin p, x≠0 → ∃ y, x*y=1)
    (a : Fin p) : sumL (units p) (fun u => character Z (u*a)) =
      (if a=0 then (p:R) else 0) - 1 := by
  by_cases ha : a=0
  · subst a
    have len : (units p).length + 1 = p := by
      simp [units, List.length_erase_of_mem (List.mem_finRange (0 : Fin p))]
      have := NeZero.ne p; omega
    have hc := congrArg (fun k : Nat => (k:R)) len
    rw [Semiring.natCast_succ] at hc
    simp only [Semiring.mul_zero, character, Fin.val_zero, Semiring.pow_zero, Sum.const,
      Semiring.mul_one, Semiring.ofNat_eq_natCast (units p).length]
    grind
  · obtain ⟨b,hab⟩ := inverse a ha
    have h := perm_sum (perm_units a b hab) (character Z)
    rw [character_sum] at h
    simpa only [scale, Sum.map, if_neg ha, CommSemiring.mul_comm a, Ring.sub_eq_add_neg,
      AddCommMonoid.zero_add] using h

def period (Z : Root p R) (H : List (Fin p)) (a : Fin p) : R :=
  sumL H (fun u => character Z (a*u))

def trace (n : Nat) (x : R) : R := sumL (List.finRange n) (fun i => x^(2^i.val))

private theorem square_sum {α} (two : (2:R)=0) (L : List α) (f : α → R) :
    (sumL L f)^2 = sumL L (fun x => (f x)^2) := by
  induction L with
  | nil => simp [sumL]; grind
  | cons x xs ih =>
    simp only [sumL]
    rw [← ih]
    grind

private theorem period_square (Z : Root p R) (two : (2:R)=0) (H : List (Fin p)) (a : Fin p) :
    (period Z H a)^2 = period Z H (2*a) := by
  rw [period, square_sum two]
  apply Sum.congr; intro u
  rw [show 2*a*u=a*u+(a*u) by grind, character_add]
  grind

private theorem period_frobenius (Z : Root p R) (two : (2:R)=0) (H : List (Fin p)) (i : Nat)
    (a : Fin p) : (period Z H a)^(2^i) = period Z H (2^i*a) := by
  induction i with
  | zero => simp [Semiring.pow_zero, Semiring.pow_one, Semiring.one_mul]
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_two, Semiring.pow_add, ih]
    rw [← show (period Z H (2^i*a))^2=period Z H (2^i*a)*period Z H (2^i*a) by grind,
      period_square Z two, Semiring.pow_succ]
    congr 1; grind

private theorem product_at (Z : Root p R) {H : List (Fin p)}
    (translate : ∀ u ∈ H, (scale H u).Perm H) (s a b : Fin p) :
    period Z H (s*a) * period Z H (s*b) =
      sumL H (fun u => sumL (scale H b) (fun w => character Z ((s*u)*(a+w)))) := by
  rw [period, CommSemiring.mul_comm, ← Sum.mul]
  apply sum_congr_mem; intro u hu
  have h := perm_sum (translate u hu).symm (fun v => character Z (s*b*v))
  rw [period, h, scale, Sum.map, CommSemiring.mul_comm (sumL ..), ← Sum.mul, scale, Sum.map]
  apply Sum.congr; intro v
  rw [← character_add]
  congr 1; grind

/-- The trace sweeps all first exponents for each fixed ratio of the second
subgroup exponent to the first. Only the zero additive frequency survives. -/
theorem trace_pair_formula (Z : Root p R) (two : (2:R)=0) {n} {H : List (Fin p)}
    (lay : Layout n H) (inverse : ∀ x : Fin p, x≠0 → ∃ y, x*y=1)
    (translate : ∀ u ∈ H, (scale H u).Perm H) (a : Fin p) (j : Fin n) :
    trace n (period Z H a * period Z H (2^j.val)) =
      (if -a ∈ coset H j.val then (p:R) else 0) - H.length := by
  let C := coset H j.val
  have sweep (w : Fin p) :
      sumL (List.finRange n) (fun i => sumL H (fun u =>
        character Z (((2:Fin p)^i.val*u)*(a+w)))) = (if w = -a then (p:R) else 0)-1 := by
    have h := perm_sum lay (fun u => character Z (u*(a+w)))
    rw [sum_flat] at h
    simp only [coset, scale, Sum.map] at h
    rw [h, unit_orbit Z inverse]
    have eqv : a+w=0 ↔ w = -a := by constructor <;> intro h <;> grind
    simp only [eqv]
  have rearrange (i : Fin n) :
      (period Z H a * period Z H (2^j.val))^(2^i.val) =
      sumL C (fun w => sumL H (fun u => character Z (((2:Fin p)^i.val*u)*(a+w)))) := by
    rw [CommSemiring.mul_pow, period_frobenius Z two, period_frobenius Z two, product_at Z translate,
      Sum.swap]
    rfl
  have nd : C.Nodup := (List.pairwise_flatMap.mp (lay.symm.nodup ((range_distinct p).erase 0))).1 j (List.mem_finRange j)
  rw [trace, Sum.congr _ rearrange, Sum.swap, Sum.congr _ sweep]
  simp only [Ring.sub_eq_add_neg, Sum.add, Sum.const, Sum.select_list C nd (-a) (fun _ => (p:R))]
  have size : C.length = H.length := by simp [C, coset, scale]
  rw [size, Semiring.ofNat_eq_natCast H.length]
  change (if -a ∈ C then (p:R) else 0) + _ = (if -a ∈ C then (p:R) else 0) + _
  congr 1
  grind only

/-- Ring operations and a duplicate-free enumeration of a subgroup. -/
structure Subgroup (H : List (Fin p)) : Prop where
  distinct : H.Nodup
  one : 1 ∈ H
  mul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H
  inv : ∀ x ∈ H, ∃ y ∈ H, x*y = 1

theorem layout_size {n} {H : List (Fin p)} (lay : Layout n H) : p = H.length*n+1 := by
  have h := lay.length_eq
  simp only [List.length_flatMap, coset, scale, List.length_map,
    List.map_const', List.length_finRange, List.sum_replicate_nat, units,
    List.length_erase_of_mem (List.mem_finRange (0 : Fin p))] at h
  have := NeZero.ne p
  rw [Nat.mul_comm]
  omega

private theorem even_cast (two : (2:R)=0) (k : Nat) (hk : k%2=0) : (k:R)=0 := by
  have e : k=2*(k/2) := by omega
  conv => lhs; rw [e, Semiring.natCast_mul]
  rw [← Semiring.ofNat_eq_natCast, two, Semiring.zero_mul]

/-- In every valid odd-degree binary period layout the full trace Gram matrix
is the identity. In particular taking i=0 gives the usual first-row formula. -/
theorem self_dual (Z : Root p R) (two : (2:R)=0) (hp : Prime p) (hp₂ : 2<p)
    {n} (odd : n%2=1) {H : List (Fin p)} (G : Subgroup H) (lay : Layout n H)
    (i j : Fin n) :
    trace n (period Z H (2^i.val) * period Z H (2^j.val)) = if i=j then 1 else 0 := by
  have size := layout_size lay
  have even := type_even hp hp₂ size odd
  have minus := negOne_mem hp H G.distinct G.one G.inv even
  have perm (u : Fin p) (hu : u∈H) : (scale H u).Perm H := by
    obtain ⟨v,hv,uv⟩ := G.inv u hu
    exact scale_perm H G.distinct u v uv (G.mul u hu) (G.mul v hv)
  rw [trace_pair_formula Z two lay (prime_inverse hp) perm]
  have hi : -((2:Fin p)^i.val) ∈ coset H i.val :=
    List.mem_map.mpr ⟨-1, minus, by grind only⟩
  have belongs : -((2:Fin p)^i.val) ∈ coset H j.val ↔ i=j :=
    ⟨fun hj => disjoint_cosets lay i j _ hi hj, fun eq => eq ▸ hi⟩
  have orderZero := even_cast two H.length even
  have periodOne : (p:R)=1 := by
    rw [size, Semiring.natCast_succ, Semiring.natCast_mul, orderZero,
      Semiring.zero_mul, AddCommMonoid.zero_add]
  simp only [belongs, periodOne, orderZero]
  grind only

end Period
end CharacterSumProofs.Gaussian
