import CharacterSumProofs.Moments

namespace CharacterSumProofs.Analytic
open Lean.Grind
open scoped Classical

section Embedding
variable {R : Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

/-- s = 1/√2, so the two real components of ζ are (s,s). -/
def re (s : R) (x : C8) : R := (x.a : R) + ((x.b : R)-(x.d : R))*s
def im (s : R) (x : C8) : R := (x.c : R) + ((x.b : R)+(x.d : R))*s
def lengthSq (s : R) (x : C8) : R := re s x*re s x+im s x*im s x

local macro "components" : tactic => `(tactic|
  (simp only [re,im,C8.add_a,C8.add_b,C8.add_c,C8.add_d,C8.mul_a,C8.mul_b,
    C8.mul_c,C8.mul_d,C8.neg_a,C8.neg_b,C8.neg_c,C8.neg_d,C8.conj,
    Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_neg]; grind))

theorem re_add (s : R) (x y : C8) : re s (x+y)=re s x+re s y := by components
theorem im_add (s : R) (x y : C8) : im s (x+y)=im s x+im s y := by components
theorem re_sub (s : R) (x y : C8) : re s (x-y)=re s x-re s y := by
  change re s (x + -y)=_; rw [re_add]; components
theorem im_sub (s : R) (x y : C8) : im s (x-y)=im s x-im s y := by
  change im s (x + -y)=_; rw [im_add]; components
theorem re_mul {s : R} (hs : 2*s*s=1) (x y : C8) :
    re s (x*y)=re s x*re s y-im s x*im s y := by components
theorem im_mul {s : R} (hs : 2*s*s=1) (x y : C8) :
    im s (x*y)=re s x*im s y+im s x*re s y := by components
theorem re_conj (s : R) (x : C8) : re s (C8.conj x)=re s x := by components
theorem im_conj (s : R) (x : C8) : im s (C8.conj x)= -im s x := by components
theorem re_abs {s : R} (hs : 2*s*s=1) (x : C8) : re s (absSq x)=lengthSq s x := by
  simp only [absSq,re_mul hs,re_conj,im_conj,lengthSq]; grind
theorem im_abs {s : R} (hs : 2*s*s=1) (x : C8) : im s (absSq x)=0 := by
  simp only [absSq,im_mul hs,re_conj,im_conj]; grind

theorem length_mul {s : R} (hs : 2*s*s=1) (x y : C8) :
    lengthSq s (x*y)=lengthSq s x*lengthSq s y := by
  simp only [lengthSq,re_mul hs,im_mul hs]; grind

theorem re_scalar (s : R) (k : Int) : re s (C8.scalar k)=(k : R) := by
  simp only [re,C8.scalar,Ring.intCast_zero]; grind
theorem im_scalar (s : R) (k : Int) : im s (C8.scalar k)=0 := by
  simp only [im,C8.scalar,Ring.intCast_zero]; grind

theorem q_scalar (n : Nat) : qSize n=C8.scalar ((2:Int)^n) :=
  (Ring.intCast_pow (α := C8) 2 n).symm
theorem re_q (s : R) (n : Nat) : re s (qSize n)=(2:R)^n := by
  rw [q_scalar,re_scalar,Ring.intCast_pow,Ring.intCast_ofNat]
theorem im_q (s : R) (n : Nat) : im s (qSize n)=0 := by rw [q_scalar,im_scalar]

theorem re_sum {α : Type} (s : R) (xs : List α) (f : α → C8) :
    re s (sumL xs f)=sumL xs (fun x => re s (f x)) := by
  induction xs with
  | nil => exact (re_scalar s 0).trans Ring.intCast_zero
  | cons a xs ih => simp only [sumL,re_add,ih]

theorem phase_length {s : R} (hs : 2*s*s=1) (n : Nat) :
    lengthSq s (phaseSum n)=(2+2*s)^n := by
  have base : lengthSq s (1+C8.zeta)=2+2*s := by
    simp only [lengthSq,re_add,im_add]
    simp only [re,im,C8.one_a,C8.one_b,C8.one_c,C8.one_d,C8.zeta,Ring.intCast_one,
      Ring.intCast_zero]; grind
  induction n with
  | zero =>
    change lengthSq s (C8.scalar 1)=_
    rw [lengthSq,re_scalar,im_scalar,Semiring.pow_zero,Ring.intCast_one]; grind
  | succ n ih =>
    change lengthSq s (phaseSum n*(1+C8.zeta))=_
    rw [length_mul hs,base,ih,Semiring.pow_succ]

private theorem norm_neg (s : R) (x : C8) : lengthSq s (-x)=lengthSq s x := by
  have hr : re s (-x)= -re s x := by components
  have hi : im s (-x)= -im s x := by components
  simp only [lengthSq,hr,hi]; grind

end Embedding

section Order
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem square_nonneg (a : R) : 0 ≤ a*a := by
  by_cases h : 0≤a
  · exact OrderedRing.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have := OrderedRing.mul_nonneg h' h'; grind

theorem length_nonneg (s : R) (a : C8) : 0 ≤ lengthSq s a := by
  have := square_nonneg (re s a); have := square_nonneg (im s a); unfold lengthSq; grind

theorem positive_certificate {s : R} (hs : 2*s*s=1) {x : C8} (h : PosSq x) : 0 ≤ re s x := by
  induction h with
  | zero => rw [show (0:C8)=C8.scalar 0 from rfl,re_scalar,Ring.intCast_zero]; grind
  | square a => exact (re_abs hs a) ▸ length_nonneg s a
  | add a b ha hb => rw [re_add]; grind

theorem squared_triangle (s : R) (a b : C8) :
    lengthSq s (a+b) ≤ 2*lengthSq s a+2*lengthSq s b := by
  have := square_nonneg (re s a-re s b); have := square_nonneg (im s a-im s b)
  simp only [lengthSq,re_add,im_add]; grind

theorem cos_pi_8_threshold (s : R) (positive : 0<s) (hs : 2*s*s=1) :
    (2+2*s)*(2+2*s)=6+8*s ∧ 8 < (2+2*s)*(2+2*s) := by
  have bound : (1:R)<4*s := by
    by_cases h : 4*s ≤ 1
    · have a : 0≤4*s := by grind
      have e := OrderedRing.mul_le_mul_of_nonneg_right h a
      grind
    · grind
  constructor <;> grind

private theorem pow_nn (x : R) (hx : 0≤x) (n : Nat) : 0≤x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.ofNat_nonneg 1
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hx

private theorem pow_le (a b : R) (ha : 0≤a) (hab : a≤b) (n : Nat) : a^n≤b^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; grind
  | succ n ih =>
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right ih ha
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hab (pow_nn b (by grind) n)
    rw [Semiring.pow_succ,Semiring.pow_succ]; grind

private theorem list_bound {α} (xs : List α) (bad : α → Bool) (threshold : R) (cost : α → R)
    (nn : ∀ a, 0≤cost a) (pay : ∀ a, bad a=true → threshold≤cost a) :
    OfNat.ofNat (α := R) (xs.filter bad).length * threshold ≤ sumL xs cost := by
  induction xs with
  | nil => simp only [List.filter_nil,List.length_nil,sumL]; grind
  | cons a xs ih =>
    by_cases h : bad a=true
    · rw [List.filter_cons_of_pos h,List.length_cons,Semiring.ofNat_succ,sumL]
      have := pay a h; grind
    · rw [List.filter_cons_of_neg h,sumL]; have := nn a; grind

/-- Count of matrices with |Z| < |μ|²/2, using squared magnitudes throughout. -/
noncomputable def badCount (s : R) (n : Nat) : Nat := ((matrices n n).filter (fun A =>
  decide (4*lengthSq s (qSize n*raw A)<lengthSq s (phaseSum n)*lengthSq s (phaseSum n)))).length

theorem random_square_chebyshev (s : R) (pos : 0<s) (hs : 2*s*s=1) (n : Nat) :
    OfNat.ofNat (α := R) (badCount s n) * ((2+2*s)*(2+2*s))^n ≤
      40*(2:R)^(n*n)*(8:R)^n := by
  let q := (2:R)^n
  let N := (2:R)^(n*n)
  let H := phaseSum n
  let L := lengthSq s H
  let d := qSize n-H
  let z (A : Rows n n) := qSize n*raw A
  let m := meanNumerator n
  let bad (A : Rows n n) := decide (4*lengthSq s (z A)<L*L)
  have q1 : (1:R)≤q := by
    have h := pow_le (1:R) 2 (by grind) (by grind) n
    simpa only [Semiring.one_pow] using h
  have npos : (0:R)≤N := pow_nn 2 (by grind) _
  have qpos : (0:R)≤q := by grind
  have lpos : 0≤L := length_nonneg _ _
  have sl : s≤1 := by
    by_cases h : s≤1
    · exact h
    · have hh : (1:R)<s := by grind
      have a := OrderedRing.mul_lt_mul_of_pos_left hh pos; grind
  have lcap : L≤q*q := by
    change lengthSq s (phaseSum n) ≤ (2:R)^n*2^n
    rw [phase_length hs,← CommSemiring.mul_pow]; exact pow_le _ _ (by grind) (by grind) _
  have qnorm : lengthSq s (qSize n)=q*q := by
    simp only [lengthSq,re_q,im_q,q]; grind
  have dcap : lengthSq s d ≤ 4*(q*q) := by
    have tri := squared_triangle s (qSize n) (-H)
    rw [norm_neg,qnorm] at tri
    change lengthSq s (qSize n + -H) ≤ _
    change lengthSq s (qSize n + -H) ≤ 2*(q*q)+2*L at tri
    grind
  have cost (A) : bad A=true → L*L ≤ 8*lengthSq s (z A-m)+8*lengthSq s d := by
    intro h
    have small : 4*lengthSq s (z A)<L*L := of_decide_eq_true h
    have e : H*H=z A + -((z A-m)+d) := by dsimp only [m,d,H,meanNumerator]; grind
    have first := squared_triangle s (z A) (-((z A-m)+d))
    rw [← e,length_mul hs,norm_neg] at first
    have second := squared_triangle s (z A-m) d
    change L*L ≤ _ at first
    grind
  have ct := list_bound (matrices n n) bad (L*L)
    (fun A => 8*lengthSq s (z A-m)+8*lengthSq s d)
    (fun A => by have := length_nonneg s (z A-m); have := length_nonneg s d; grind) cost
  change OfNat.ofNat (α := R) (badCount s n)*(L*L) ≤ _ at ct
  rw [Sum.add,Sum.mul,Sum.const,matrices_length] at ct
  have castPow (k : Nat) : OfNat.ofNat (α := R) (2^k)=(2:R)^k := by
    induction k with
    | zero => rw [Nat.pow_zero,Semiring.pow_zero]
    | succ j ih => rw [Nat.pow_succ,Semiring.ofNat_mul,ih,Semiring.pow_succ]
  rw [castPow] at ct
  have var := congrArg (re s) (random_square_t_code_moments n).2
  have r1 : re s 1=1 := (re_scalar s 1).trans Ring.intCast_one
  have i1 : im s 1=0 := im_scalar s 1
  have sub0 (x : R) : x-0=x := by grind
  simp only [re_sum,re_mul hs,im_mul hs,re_sub,im_sub,re_q,im_q,re_abs hs,im_abs hs,
    r1,i1,Semiring.zero_mul,Semiring.mul_zero,sub0,Semiring.add_zero] at var
  change sumL (matrices n n) (fun A => lengthSq s (z A-m))=N*(q-1)*(q*q-L) at var
  rw [var] at ct
  have quad := square_nonneg q
  have h₁ := OrderedRing.mul_nonneg (show 0≤q-1 by grind) lpos
  have h₂ := OrderedRing.mul_nonneg (show 0≤q-1 by grind) quad
  have scalarBound : 8*((q-1)*(q*q-L))+8*lengthSq s d ≤ 40*(q*q*q) := by grind
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left scalarBound npos
  have Lpow : ((2+2*s)*(2+2*s))^n=L*L := by rw [CommSemiring.mul_pow,← phase_length hs]
  have qpow : (8:R)^n=q*q*q := by
    have eight : (8:R)=2*2*2 := by grind
    rw [eight,CommSemiring.mul_pow,CommSemiring.mul_pow]
  rw [Lpow,qpow]
  change _ ≤ 40*N*(q*q*q)
  change _ ≤ 8*(N*(q-1)*(q*q-L))+N*(8*lengthSq s d) at ct
  grind

end Order

end CharacterSumProofs.Analytic
