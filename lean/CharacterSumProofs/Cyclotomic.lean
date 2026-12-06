import Init

namespace CharacterSumProofs
open Lean.Grind

/-- Coefficients in the ordered power basis 1, w, w², w³, with w⁴ = -1. -/
@[ext] structure C8 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace C8

def scalar (a : Int) : C8 := ⟨a, 0, 0, 0⟩
def add (x y : C8) : C8 := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def neg (x : C8) : C8 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def mul (x y : C8) : C8 :=
  ⟨x.a*y.a-x.b*y.d-x.c*y.c-x.d*y.b,
   x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a-x.d*y.d,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
instance : Add C8 := ⟨add⟩
instance : Neg C8 := ⟨neg⟩
instance : Sub C8 := ⟨fun x y => x + -y⟩
instance : Mul C8 := ⟨mul⟩
instance : OfNat C8 n := ⟨scalar n⟩
instance : NatCast C8 := ⟨fun n => scalar n⟩
instance : IntCast C8 := ⟨scalar⟩
instance : SMul Nat C8 := ⟨fun n x => scalar n * x⟩
instance : SMul Int C8 := ⟨fun n x => scalar n * x⟩
def pow (x : C8) : Nat → C8
  | 0 => 1
  | n + 1 => pow x n * x
instance : HPow C8 Nat C8 := ⟨pow⟩

@[simp] theorem add_a (x y : C8) : (x+y).a = x.a+y.a := rfl
@[simp] theorem add_b (x y : C8) : (x+y).b = x.b+y.b := rfl
@[simp] theorem add_c (x y : C8) : (x+y).c = x.c+y.c := rfl
@[simp] theorem add_d (x y : C8) : (x+y).d = x.d+y.d := rfl
@[simp] theorem mul_a (x y : C8) : (x*y).a = x.a*y.a-x.b*y.d-x.c*y.c-x.d*y.b := rfl
@[simp] theorem mul_b (x y : C8) : (x*y).b = x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c := rfl
@[simp] theorem mul_c (x y : C8) : (x*y).c = x.a*y.c+x.b*y.b+x.c*y.a-x.d*y.d := rfl
@[simp] theorem mul_d (x y : C8) : (x*y).d = x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a := rfl
@[simp] theorem neg_a (x : C8) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : C8) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : C8) : (-x).c = -x.c := rfl
@[simp] theorem neg_d (x : C8) : (-x).d = -x.d := rfl
@[simp] theorem num_a (n : Nat) : ((OfNat.ofNat n : C8)).a = (n : Int) := rfl
@[simp] theorem num_b (n : Nat) : ((OfNat.ofNat n : C8)).b = 0 := rfl
@[simp] theorem num_c (n : Nat) : ((OfNat.ofNat n : C8)).c = 0 := rfl
@[simp] theorem num_d (n : Nat) : ((OfNat.ofNat n : C8)).d = 0 := rfl
@[simp] theorem smul_a (n : Int) (x : C8) : (n • x).a = (scalar n * x).a := rfl
@[simp] theorem smul_b (n : Int) (x : C8) : (n • x).b = (scalar n * x).b := rfl
@[simp] theorem smul_c (n : Int) (x : C8) : (n • x).c = (scalar n * x).c := rfl
@[simp] theorem smul_d (n : Int) (x : C8) : (n • x).d = (scalar n * x).d := rfl
@[simp] theorem cast_a (n : Int) : ((Int.cast n : C8)).a = n := rfl
@[simp] theorem cast_b (n : Int) : ((Int.cast n : C8)).b = 0 := rfl
@[simp] theorem cast_c (n : Int) : ((Int.cast n : C8)).c = 0 := rfl
@[simp] theorem cast_d (n : Int) : ((Int.cast n : C8)).d = 0 := rfl

@[simp] theorem zero_a : (0 : C8).a = 0 := rfl
@[simp] theorem zero_b : (0 : C8).b = 0 := rfl
@[simp] theorem zero_c : (0 : C8).c = 0 := rfl
@[simp] theorem zero_d : (0 : C8).d = 0 := rfl
@[simp] theorem one_a : (1 : C8).a = 1 := rfl
@[simp] theorem one_b : (1 : C8).b = 0 := rfl
@[simp] theorem one_c : (1 : C8).c = 0 := rfl
@[simp] theorem one_d : (1 : C8).d = 0 := rfl

local macro "coords" : tactic => `(tactic| (intros; apply C8.ext <;> simp [scalar] <;> grind))

theorem mul_comm (x y : C8) : x*y = y*x := by coords
theorem mul_assoc (x y z : C8) : x*y*z = x*(y*z) := by coords
theorem left_distrib (x y z : C8) : x*(y+z) = x*y+x*z := by coords

instance : CommRing C8 where
  add_zero := by coords
  add_comm := by coords
  add_assoc := by coords
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  mul_one := by coords
  left_distrib := left_distrib
  one_mul := by coords
  right_distrib := by coords
  mul_zero := by coords
  zero_mul := by coords
  pow_zero := by intros; rfl
  pow_succ := by intros; rfl
  ofNat_succ := by coords
  neg_add_cancel := by coords
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := by coords
  intCast_neg := by coords

def zeta : C8 := ⟨0,1,0,0⟩
def conj (x : C8) : C8 := ⟨x.a,-x.d,-x.c,-x.b⟩
def realSubfield (a b : Int) : C8 := ⟨a,b,0,-b⟩
def normSq (x : C8) : Int × Int :=
  (x.a^2+x.b^2+x.c^2+x.d^2, x.a*x.b+x.b*x.c+x.c*x.d-x.d*x.a)

theorem conj_mul_self (x : C8) :
    conj x * x = realSubfield (normSq x).1 (normSq x).2 := by
  apply C8.ext <;> simp [conj, realSubfield, normSq] <;> grind

@[simp] theorem conj_add (x y : C8) : conj (x+y) = conj x + conj y := by
  apply C8.ext <;> simp [conj] <;> grind
@[simp] theorem conj_mul (x y : C8) : conj (x*y) = conj x * conj y := by
  apply C8.ext <;> simp [conj] <;> grind
@[simp] theorem conj_scalar (n : Int) : conj (scalar n) = scalar n := by
  apply C8.ext <;> simp [conj, scalar]

theorem zeta_pow_four : zeta ^ 4 = -1 := by decide
theorem zeta_pow_eight : zeta ^ 8 = 1 := by decide
theorem zeta_sub_one_pow_four_dvd_two :
    (zeta-1)^4 = 2 * (⟨0,-2,3,-2⟩ : C8) ∧
    (zeta-1)^4 * (⟨0,-2,-3,-2⟩ : C8) = 2 := by decide

/-- Pascal's recurrence with zero padding outside the triangle. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => binom n j + binom n (j+1)

def partialSum (d : C8) (T : Nat) : Nat → C8
  | 0 => 0
  | m+1 => partialSum d T m + d^m * (binom T m : C8)

private theorem pascalSum (d : C8) (T m : Nat) :
    (1+d)*partialSum d T (m+1) =
      partialSum d (T+1) (m+1) + d^(m+1)*(binom T m : C8) := by
  induction m with
  | zero => simp [partialSum, binom, Semiring.pow_zero, Semiring.pow_succ,
      Semiring.natCast_one]; grind
  | succ m ih =>
    simp only [partialSum, binom, Semiring.natCast_add, Semiring.pow_succ] at *
    grind

private theorem partial_zero (d : C8) (m : Nat) : partialSum d 0 (m+1) = 1 := by
  induction m with
  | zero => simp [partialSum, binom, Semiring.pow_zero, Semiring.natCast_one]; grind
  | succ m ih =>
    change partialSum d 0 (m+1) + _ = 1
    rw [ih]; simp only [binom, Semiring.natCast_zero]; grind

private theorem binomial_remainder (d : C8) (T m : Nat) :
    ∃ r : C8, (1+d)^T = partialSum d T m + d^m*r := by
  cases m with
  | zero => exact ⟨(1+d)^T, by simp only [partialSum, Semiring.pow_zero]; grind⟩
  | succ m =>
    induction T with
    | zero => exact ⟨0, by rw [partial_zero, Semiring.pow_zero]; grind⟩
    | succ T ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨(1+d)*r+(binom T m : C8), by
        have := pascalSum d T m
        rw [Semiring.pow_succ, hr]; grind⟩

/-- A single quotient has four integer coordinates, giving simultaneous congruences. -/
def CoordMod (m : Int) (x y : C8) : Prop :=
  m ∣ x.a-y.a ∧ m ∣ x.b-y.b ∧ m ∣ x.c-y.c ∧ m ∣ x.d-y.d

theorem binomial_truncation (z u : C8) (e : Nat) (he : (z-1)^e = 2*u) (T p : Nat) :
    CoordMod (2^p) (z^T) (partialSum (z-1) T (e*p)) := by
  obtain ⟨r, hr⟩ := binomial_remainder (z-1) T (e*p)
  have hz : 1+(z-1) = z := by grind
  have iterate (x : C8) (k j : Nat) : x^(k*j) = (x^k)^j := by
    induction j with
    | zero => simp [Semiring.pow_zero]
    | succ j ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]
  rw [hz, iterate, he, CommSemiring.mul_pow] at hr
  have hs : (2:C8)^p = scalar ((2:Int)^p) := (Ring.intCast_pow (α := C8) 2 p).symm
  rw [hs, C8.mul_assoc] at hr
  generalize u^p*r = v at hr
  generalize partialSum (z-1) T (e*p) = w at *
  rw [hr]
  exact ⟨⟨v.a, by simp [scalar]; omega⟩, ⟨v.b, by simp [scalar]; omega⟩,
    ⟨v.c, by simp [scalar]; omega⟩, ⟨v.d, by simp [scalar]; omega⟩⟩

theorem two_adic_binomial_truncation (T p : Nat) :
    CoordMod (2^p) (zeta^T) (partialSum (zeta-1) T (4*p)) :=
  binomial_truncation _ _ _ zeta_sub_one_pow_four_dvd_two.1 T p

theorem order_four_truncation (T p : Nat) :
    CoordMod (2^p) ((zeta^2)^T) (partialSum (zeta^2-1) T (2*p)) :=
  binomial_truncation _ (-(zeta^2)) 2 (by decide) T p

theorem order_two_truncation (T p : Nat) :
    CoordMod (2^p) ((-1:C8)^T) (partialSum ((-1:C8)-1) T p) := by
  simpa using binomial_truncation (-1) (-1) 1 (by decide) T p

section Presentation
variable {R : Type} [CommRing R]
attribute [local instance] Ring.intCast

/-- Evaluation of the degree-less-than-four normal form in another ring. -/
def specialize (w : R) (x : C8) : R :=
  (x.a : R) + (x.b : R)*w + (x.c : R)*w^2 + (x.d : R)*w^3

theorem specialize_mul (w : R) (hw : w^4 = -1) (x y : C8) :
    specialize w (x*y)=specialize w x*specialize w y := by
  simp only [specialize,mul_a,mul_b,mul_c,mul_d,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul]
  grind

theorem specialize_add (w : R) (x y : C8) : specialize w (x+y)=specialize w x+specialize w y := by
  simp only [specialize,add_a,add_b,add_c,add_d,Ring.intCast_add]; grind

def polynomialValue (w : R) : List Int → R
  | [] => 0
  | a::p => (a : R)+w*polynomialValue w p

theorem specialization (w : R) (hw : w^4 = -1) (p : List Int) :
    specialize w (polynomialValue zeta p)=polynomialValue w p := by
  have hc (a : Int) : specialize w (Int.cast a)= (a : R) := by
    simp only [specialize,cast_a,cast_b,cast_c,cast_d,Ring.intCast_zero]; grind
  have hz : specialize w zeta=w := by
    simp only [specialize,zeta,Ring.intCast_zero,Ring.intCast_one]; grind
  induction p with
  | nil => exact (hc 0).trans Ring.intCast_zero
  | cons a p ih => simp only [polynomialValue,specialize_add,specialize_mul w hw,hc,hz,ih]

theorem normal_form (x : C8) : polynomialValue zeta [x.a,x.b,x.c,x.d]=x := by
  apply C8.ext <;> simp [polynomialValue,zeta] <;> grind

end Presentation

/-- Absolute field norm obtained by conjugating the real-subfield norm. -/
def absoluteNorm (x : C8) : Int := (normSq x).1^2-2*(normSq x).2^2

theorem zeta_sub_one_norm_two : absoluteNorm (zeta-1)=2 := by decide

theorem zeta_mod_eight (t : Nat) : zeta^t=zeta^(t%8) := by
  have e := Nat.mod_add_div t 8
  conv => lhs; rw [← e,Semiring.pow_add]
  have blocks (k : Nat) : zeta^(8*k)=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,Semiring.pow_add,ih,zeta_pow_eight]; rfl
  rw [blocks,Semiring.mul_one]

end C8
end CharacterSumProofs
