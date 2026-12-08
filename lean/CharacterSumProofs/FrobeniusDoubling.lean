import Init

/-! Stationary products with column sources.  The order in the split law matters
even when the entries of the transfer matrix commute. -/
namespace CharacterSumProofs.Frobenius
open Lean.Grind

/-- The four preservation laws characterize a unital ring endomorphism. -/
structure Endo (R : Type) [Add R] [Mul R] [OfNat R 0] [OfNat R 1] where
  act : R → R
  zero : act 0 = 0
  one : act 1 = 1
  add : ∀ x y, act (x + y) = act x + act y
  mul : ∀ x y, act (x * y) = act x * act y

def iter {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem iter_add {X} (f : X → X) (j k) (x : X) :
    iter f (j+k) x = iter f j (iter f k x) := by
  induction j with
  | zero => simp [iter]
  | succ j ih => rw [Nat.succ_add]; exact congrArg f ih

section Matrices
variable {R : Type} [Semiring R]

abbrev Matrix (K : Nat) (R : Type) := Fin K → Fin K → R

private def total : {K : Nat} → (Fin K → R) → R
  | 0, _ => 0
  | k+1, f => f 0 + @total k (fun i => f i.succ)

private theorem total_zero (k : Nat) : total (fun _ : Fin k => (0:R)) = 0 := by
  induction k <;> simp [total, *, Semiring.add_zero]

private theorem total_add {k} (f g : Fin k → R) :
    total (fun i => f i + g i) = total f + total g := by
  induction k with
  | zero => simp [total, Semiring.add_zero]
  | succ k ih =>
    simp only [total, ih]
    simp only [Semiring.add_assoc, AddCommMonoid.add_left_comm]

private theorem total_left {k} (c : R) (f : Fin k → R) :
    total (fun i => c * f i) = c * total f := by
  induction k with
  | zero => simp [total, Semiring.mul_zero]
  | succ k ih => simp [total, ih, Semiring.left_distrib]

private theorem total_right {k} (f : Fin k → R) (c : R) :
    total (fun i => f i * c) = total f * c := by
  induction k with
  | zero => simp [total, Semiring.zero_mul]
  | succ k ih => simp [total, ih, Semiring.right_distrib]

private theorem total_swap {k l} (f : Fin k → Fin l → R) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction k with
  | zero => simp [total, total_zero]
  | succ k ih => simp only [total, total_add, ih]

def identity (K : Nat) : Matrix K R := fun i j => if i = j then 1 else 0

def mmul {K} (A B : Matrix K R) : Matrix K R := fun i j => total fun r => A i r * B r j

def entrywise {K} (σ : Endo R) (A : Matrix K R) : Matrix K R :=
  fun i j => σ.act (A i j)

theorem mmul_assoc {K} (A B C : Matrix K R) :
    mmul (mmul A B) C = mmul A (mmul B C) := by
  funext i j
  simp only [mmul, ← total_left, ← total_right, Semiring.mul_assoc]
  apply total_swap

private theorem total_pick {k} (i : Fin k) (f : Fin k → R) :
    total (fun j => if i = j then f j else 0) = f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun r => ?_) i
    · simp [total, Ne.symm (Fin.succ_ne_zero _), total_zero, Semiring.add_zero]
    · simp [total, Fin.succ_ne_zero, ih, AddCommMonoid.zero_add]

theorem identity_mmul {K} (A : Matrix K R) : mmul (identity K) A = A := by
  funext i j
  rw [mmul, ← total_pick i (fun r => A r j)]
  congr 1; funext r
  by_cases h : i = r <;> simp [identity, h, Semiring.one_mul, Semiring.zero_mul]

theorem entrywise_identity {K} (σ : Endo R) : entrywise σ (identity K) = identity K := by
  funext i j; by_cases h : i = j <;> simp [entrywise, identity, h, σ.one, σ.zero]

private theorem map_total (σ : Endo R) {K} (f : Fin K → R) :
    σ.act (total f) = total (fun i => σ.act (f i)) := by
  induction K with
  | zero => exact σ.zero
  | succ k ih => simp only [total, σ.add, ih]

theorem entrywise_mmul {K} (σ : Endo R) (A B : Matrix K R) :
    entrywise σ (mmul A B) = mmul (entrywise σ A) (entrywise σ B) := by
  funext i j; simp only [entrywise, mmul, map_total, σ.mul]

/-- The j-fold matrix twist performs exactly one j-fold scalar twist per entry. -/
theorem twist_entry {K} (σ : Endo R) (j : Nat) (A : Matrix K R) (r c : Fin K) :
    iter (entrywise σ) j A r c = iter σ.act j (A r c) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg σ.act ih

theorem twist_mmul {K} (σ : Endo R) (j) (A B : Matrix K R) :
    iter (entrywise σ) j (mmul A B) =
      mmul (iter (entrywise σ) j A) (iter (entrywise σ) j B) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iter, ih, entrywise_mmul]

def product {K} (σ : Endo R) (T : Matrix K R) : Nat → Matrix K R
  | 0 => identity K
  | m+1 => mmul (iter (entrywise σ) m T) (product σ T m)

theorem product_split {K} (σ : Endo R) (T : Matrix K R) (j k : Nat) :
    product σ T (j+k) = mmul (iter (entrywise σ) j (product σ T k)) (product σ T j) := by
  induction k with
  | zero =>
    have h : iter (entrywise σ) j (identity K) = identity K := by
      induction j <;> simp [iter, *, entrywise_identity]
    simp [product, h, identity_mmul]
  | succ k ih =>
    rw [Nat.add_succ, product, ih, product, twist_mmul, ← iter_add, mmul_assoc]

theorem product_double {K} (σ : Endo R) (T : Matrix K R) (m) :
    product σ T (2*m) = mmul (iter (entrywise σ) m (product σ T m)) (product σ T m) := by
  simpa [Nat.two_mul] using product_split σ T m m

theorem product_double_succ {K} (σ : Endo R) (T : Matrix K R) (m) :
    product σ T (2*m+1) = mmul (iter (entrywise σ) (2*m) T) (product σ T (2*m)) := rfl
end Matrices

/-- Coefficients in degree zero and one of a polynomial modulo ε². -/
@[ext] structure Dual (R : Type) where
  base : R
  tangent : R

namespace Dual
variable {R : Type} [Semiring R]

instance : Add (Dual R) := ⟨fun x y => ⟨x.base + y.base, x.tangent + y.tangent⟩⟩
instance : Mul (Dual R) := ⟨fun x y => ⟨x.base*y.base, x.tangent*y.base + x.base*y.tangent⟩⟩
instance (n : Nat) : OfNat (Dual R) n := ⟨⟨OfNat.ofNat n, 0⟩⟩

def epsilon : Dual R := ⟨0, 1⟩

theorem epsilon_square : (epsilon : Dual R) * epsilon = 0 := by
  apply Dual.ext
  · exact Semiring.zero_mul _
  · change (1:R)*0 + 0*1 = 0
    simp [Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero]

def lift (σ : Endo R) : Endo (Dual R) where
  act x := ⟨σ.act x.base, σ.act x.tangent⟩
  zero := Dual.ext σ.zero σ.zero
  one := Dual.ext σ.one σ.zero
  add x y := Dual.ext (σ.add ..) (σ.add ..)
  mul x y := Dual.ext (σ.mul ..) (by change σ.act (_ + _) = _ + _; rw [σ.add, σ.mul, σ.mul])

theorem lift_epsilon (σ : Endo R) : (lift σ).act epsilon = epsilon := Dual.ext σ.zero σ.one

@[simp] theorem base_add (x y : Dual R) : (x+y).base = x.base+y.base := rfl
@[simp] theorem tangent_add (x y : Dual R) : (x+y).tangent = x.tangent+y.tangent := rfl
@[simp] theorem base_mul (x y : Dual R) : (x*y).base = x.base*y.base := rfl
@[simp] theorem tangent_mul (x y : Dual R) : (x*y).tangent = x.tangent*y.base+x.base*y.tangent := rfl
@[simp] theorem base_num (n) : (OfNat.ofNat n : Dual R).base = OfNat.ofNat n := rfl
@[simp] theorem tangent_num (n) : (OfNat.ofNat n : Dual R).tangent = 0 := rfl

@[simp] theorem base_one : (1 : Dual R).base = 1 := rfl
@[simp] theorem base_zero : (0 : Dual R).base = 0 := rfl
@[simp] theorem tangent_one : (1 : Dual R).tangent = 0 := rfl
@[simp] theorem tangent_zero : (0 : Dual R).tangent = 0 := rfl

attribute [local instance] Semiring.natCast

private def power (a : Dual R) : Nat → Dual R
  | 0 => 1
  | n+1 => power a n * a

instance : Semiring (Dual R) where
  natCast := ⟨fun n => ⟨Nat.cast n, 0⟩⟩
  nsmul := ⟨fun n x => ⟨Nat.cast n, 0⟩ * x⟩
  npow := ⟨power⟩
  add_zero x := Dual.ext (Semiring.add_zero _) (Semiring.add_zero _)
  add_comm x y := Dual.ext (Semiring.add_comm ..) (Semiring.add_comm ..)
  add_assoc x y z := Dual.ext (Semiring.add_assoc ..) (Semiring.add_assoc ..)
  mul_one x := by apply Dual.ext <;> simp [Semiring.mul_one, Semiring.mul_zero, Semiring.add_zero]
  one_mul x := by apply Dual.ext <;> simp [Semiring.one_mul, Semiring.zero_mul, AddCommMonoid.zero_add]
  zero_mul x := by apply Dual.ext <;> simp [Semiring.zero_mul, Semiring.add_zero]
  mul_zero x := by apply Dual.ext <;> simp [Semiring.mul_zero, Semiring.add_zero]
  mul_assoc x y z := by
    apply Dual.ext <;> simp [Semiring.mul_assoc, Semiring.left_distrib,
      Semiring.right_distrib, Semiring.add_assoc]
  left_distrib x y z := by
    apply Dual.ext <;> simp [Semiring.left_distrib, Semiring.add_assoc, Semiring.add_comm,
      AddCommMonoid.add_left_comm]
  right_distrib x y z := by
    apply Dual.ext <;> simp [Semiring.right_distrib, Semiring.add_assoc, Semiring.add_comm,
      AddCommMonoid.add_left_comm]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := Dual.ext (Semiring.ofNat_succ n) (Semiring.add_zero _).symm
  ofNat_eq_natCast n := Dual.ext (Semiring.ofNat_eq_natCast n) rfl

section RingStructure
variable {S : Type} [Ring S]
attribute [local instance] Ring.intCast Ring.zsmul
instance : Ring (Dual S) where
  neg := fun x => ⟨-x.base, -x.tangent⟩
  sub := fun x y => ⟨x.base-y.base, x.tangent-y.tangent⟩
  intCast := ⟨fun i => ⟨Int.cast i, 0⟩⟩
  zsmul := ⟨fun i x => ⟨i • x.base, i • x.tangent⟩⟩
  neg_add_cancel x := Dual.ext (Ring.neg_add_cancel _) (Ring.neg_add_cancel _)
  sub_eq_add_neg x y := Dual.ext (Ring.sub_eq_add_neg ..) (Ring.sub_eq_add_neg ..)
  neg_zsmul i x := Dual.ext (Ring.neg_zsmul ..) (Ring.neg_zsmul ..)
  intCast_ofNat n := Dual.ext (Ring.intCast_ofNat _) rfl
  intCast_neg i := Dual.ext (Ring.intCast_neg _) (by change (0:S) = -0; grind [Ring.neg_add_cancel (0:S), Semiring.add_zero])
  zsmul_natCast_eq_nsmul n x := by
    apply Dual.ext
    · exact (Ring.zsmul_natCast_eq_nsmul ..).trans (Semiring.nsmul_eq_natCast_mul ..)
    · change (n:Int) • x.tangent = 0*x.base + Nat.cast n*x.tangent
      rw [Ring.zsmul_natCast_eq_nsmul, Semiring.nsmul_eq_natCast_mul,
        Semiring.zero_mul, AddCommMonoid.zero_add]
end RingStructure

instance {S : Type} [CommRing S] : CommRing (Dual S) where
  mul_comm x y := by apply Dual.ext <;> simp [CommSemiring.mul_comm, Semiring.add_comm]

private theorem total_dual {K} (f : Fin K → Dual R) :
    total f = ⟨total (fun k => (f k).base), total (fun k => (f k).tangent)⟩ := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [total, ih]
    rfl

/-- The lower left block of the product comes from both mixed terms. -/
theorem matrix_product {K} (A' B' A B : Matrix K R) :
    mmul (fun i j => (⟨A' i j, B' i j⟩ : Dual R)) (fun i j => ⟨A i j, B i j⟩) =
      fun i j => ⟨mmul A' A i j, mmul B' A i j + mmul A' B i j⟩ := by
  funext i j
  rw [mmul, total_dual]
  exact Dual.ext rfl (total_add ..)

end Dual

/-- Congruence modulo a scalar, meaningful also in rings with zero divisors. -/
def Cong {R : Type} [Semiring R] (d x y : R) : Prop := ∃ z : R, x = y + d*z

section Digits
variable {R : Type} [Semiring R]

theorem Endo.numeral (σ : Endo R) (n : Nat) : σ.act (OfNat.ofNat n) = OfNat.ofNat n := by
  induction n with
  | zero => exact σ.zero
  | succ n ih => rw [Semiring.ofNat_succ, σ.add, ih, σ.one]

theorem three_digits {F : Type} (σ : Endo R) (s : F → F) (teich : F → R)
    (compat : ∀ u, σ.act (teich u) = teich (s u)) (m) {w : R} {u v z : F}
    (digits : Cong 8 w (teich u + 2*teich v + 4*teich z)) :
    Cong 8 (iter σ.act m w)
      (teich (iter s m u) + 2*teich (iter s m v) + 4*teich (iter s m z)) := by
  induction m with
  | zero => exact digits
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨σ.act r, ?_⟩
    simp only [iter, hr, σ.add, σ.mul, compat, σ.numeral]

end Digits
end CharacterSumProofs.Frobenius
