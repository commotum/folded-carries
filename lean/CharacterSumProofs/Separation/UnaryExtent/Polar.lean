import CharacterSumProofs.Separation.UnaryExtent.Alternating
import CharacterSumProofs.Separation.UnaryExtent.Skew

namespace CharacterSumProofs.Separation
open Lean.Grind

variable {K : Type} [Field K]

inductive CubicFamily where | kasami | welch

def CubicFamily.indices : CubicFamily → Int × Int × Int
  | .kasami => (0,2,3)
  | .welch => (0,-2,1)

def sixPairs (v : Int × Int × Int) : List (Int × Int) :=
  [(v.1,v.2.1),(v.1,v.2.2),(v.2.1,v.1),(v.2.1,v.2.2),(v.2.2,v.1),(v.2.2,v.2.1)]

def CubicFamily.adjoint (f : CubicFamily) (T : Int → K → K) (t : K) : SigmaPoly K 6 :=
  match f with
  | .kasami => .cons (T (0) t) (.cons (T (1) t) (.cons (T (0) t) (.cons 0 (.cons (T (1) t) (.cons (T (3) t) (.top (T (3) t)))))))
  | .welch => .cons (T (2) t) (.cons (T (3) t) (.cons (T (2) t) (.cons 0 (.cons (T (3) t) (.cons (T (5) t) (.top (T (5) t)))))))

structure GeneratorPowers (g : BinaryGenerator K) where
  T : Int → K → K
  zero : ∀ x, T 0 x = x
  next : ∀ x, g.S x = T 1 x
  comp : ∀ i j x, T i (T j x) = T (i+j) x
  add : ∀ i x y, T i (x+y) = T i x + T i y
  mul : ∀ i x y, T i (x*y) = T i x * T i y
  unit : ∀ i, T i 1 = 1

theorem GeneratorPowers.nonzero {g : BinaryGenerator K} (A : GeneratorPowers g)
    (i : Int) (ht : t ≠ 0) : A.T i t ≠ 0 := by
  have z (j : Int) : A.T j 0 = 0 := by
    have := A.add j 0 0; rw [AddCommMonoid.zero_add] at this; grind
  intro e
  have eqn := congrArg (A.T (-i)) e
  rw [A.comp,show -i+i=0 by omega,A.zero,z] at eqn; exact ht eqn

theorem welch_index_congruence (s : Nat) : ((-2:Int)*s-1) = -((2*s+1 : Nat) : Int) := by
  simp; omega

theorem kasami_welch_degree_six (f : CubicFamily) {g : BinaryGenerator K} (A : GeneratorPowers g)
    (t : K) (ht : t ≠ 0) :
    (f.adjoint A.T t).lead ≠ 0 ∧ ∀ x, (f.adjoint A.T t).eval g x =
      sumL (sixPairs f.indices) (fun ij => A.T (3-ij.2) t * A.T (3+ij.1-ij.2) x) := by
  constructor
  · cases f <;> exact A.nonzero _ ht
  · intro x; cases f <;>
      simp only [CubicFamily.adjoint,SigmaPoly.eval,CubicFamily.indices,sixPairs,sumL,A.next,A.comp]
    all_goals simp (config := { decide := true }) only [Int.reduceAdd,Int.reduceSub,A.zero]
    all_goals grind

/-- The mixed third difference at directions 1,x,y. The alternating
eight-corner formula works in all characteristics. -/
def cubicValue (v : Int × Int × Int) (T : Int → K → K) (z : K) :=
  T v.1 z * T v.2.1 z * T v.2.2 z

theorem cubic_polarization {g : BinaryGenerator K} (A : GeneratorPowers g)
    (v : Int × Int × Int) (x y : K) :
    let f := cubicValue v A.T
    f (1+x+y) - f (1+x) - f (1+y) - f (x+y) + f 1 + f x + f y =
      sumL (sixPairs v) (fun ij => A.T ij.1 x * A.T ij.2 y) := by
  simp only [cubicValue,A.add,A.unit,sixPairs,sumL]; grind

theorem trace_polar_kernel (f : CubicFamily) {g : BinaryGenerator K} (A : GeneratorPowers g)
    (tr : K → K) (ta : ∀ u v, tr (u+v)=tr u+tr v) (tz : tr 0=0)
    (inv : ∀ j x, tr (A.T j x)=tr x) (sep : ∀ a, (∀ y, tr (a*y)=0) → a=0)
    (t x : K) (ht : t ≠ 0) :
    (∀ y, sumL (sixPairs f.indices) (fun ij => tr (t*A.T ij.1 x*A.T ij.2 y)) = 0) ↔
      (f.adjoint A.T t).eval g x = 0 := by
  have term (i j : Int) (y : K) :
      tr (t*A.T i x*A.T j y) = tr ((A.T (3-j) t*A.T (3+i-j) x)*A.T 3 y) := by
    rw [← inv (3-j) (t*A.T i x*A.T j y),A.mul,A.mul,A.comp,A.comp,
      show 3-j+i=3+i-j by omega,show 3-j+j=3 by omega]
  have collect (pairs : List (Int × Int)) (y : K) :
      sumL pairs (fun ij => tr (t*A.T ij.1 x*A.T ij.2 y)) =
        tr (sumL pairs (fun ij => A.T (3-ij.2) t*A.T (3+ij.1-ij.2) x)*A.T 3 y) := by
    induction pairs with
    | nil => simp only [sumL,Semiring.zero_mul,tz]
    | cons ij ps ih => rw [sumL,sumL,Semiring.right_distrib,ta,term,ih]
  simp only [collect,← (kasami_welch_degree_six f A t ht).2 x]
  constructor
  · intro h; apply sep; intro y
    have := h (A.T (-3) y); rwa [A.comp,show (3:Int)+(-3)=0 by decide,A.zero] at this
  · intro h y; rw [h,Semiring.zero_mul,tz]

structure BinaryTrace {g : BinaryGenerator K} (A : GeneratorPowers g) where
  bit : K → Bool
  add : ∀ u v, bit (u+v) = (bit u ^^ bit v)
  invariant : ∀ j x, bit (A.T j x) = bit x
  nondegenerate : ∀ a, (∀ y, bit (a*y)=false) → a=0

def polarValue (f : CubicFamily) {g : BinaryGenerator K} (A : GeneratorPowers g)
    (t x y : K) := sumL (sixPairs f.indices) (fun ij => t*A.T ij.1 x*A.T ij.2 y)

def traceAlternating (f : CubicFamily) {g : BinaryGenerator K} (A : GeneratorPowers g)
    (tr : BinaryTrace A) (two : (2:K)=0) (t : K) : BinaryAlternating K where
  B x y := tr.bit (polarValue f A t x y)
  add x y z := by
    rw [← tr.add]; apply congrArg tr.bit
    unfold polarValue; rw [← Sum.add]; apply Sum.congr; intro ij; rw [A.add]; grind
  symm x y := by
    apply congrArg tr.bit; simp only [polarValue,sixPairs,sumL]; grind
  diag x := by
    have base : tr.bit 0=false := by
      have e := tr.add 0 0; rwa [AddCommMonoid.zero_add,Bool.xor_self] at e
    rw [← base]; apply congrArg tr.bit
    have h (a b : Int) : t*A.T a x*A.T b x + t*A.T b x*A.T a x = 0 := by
      have := congrArg (· * (t*A.T a x*A.T b x)) two; grind
    simp only [polarValue,sixPairs,sumL]
    have := h f.indices.1 f.indices.2.1; have := h f.indices.1 f.indices.2.2
    have := h f.indices.2.1 f.indices.2.2; grind

/-- No parity hypothesis on the rank is needed. Plane elimination gives
the even rank 2p and the degree-six root theorem bounds the actual radical. -/
theorem kasami_welch_polar_rank (f : CubicFamily) {g : BinaryGenerator K} (A : GeneratorPowers g)
    (tr : BinaryTrace A) (two : (2:K)=0) (t : K) (ht : t≠0)
    (xs : List K) (nd : xs.Nodup) (full : ∀ x, x∈xs) (n : Nat) (card : xs.length=2^n)
    (odd : n%2=1) :
    let rad := (traceAlternating f A tr two t).radical xs
    rad.length ≤ 32 ∧ ∃ p, 2^(2*p)*rad.length=2^n ∧ n-5 ≤ 2*p := by
  classical
  intro rad
  let lift := fun b : Bool => if b then (1:K) else 0
  let T := fun x => lift (tr.bit x)
  have lift_add (a b : Bool) : lift (a ^^ b)=lift a+lift b := by
    cases a <;> cases b <;> dsimp [lift] <;> grind
  have tz : tr.bit 0=false := by
    have e := tr.add 0 0; rwa [AddCommMonoid.zero_add,Bool.xor_self] at e
  have add (x y : K) : T (x+y)=T x+T y := by simp only [T,tr.add,lift_add]
  have zero : T 0=0 := by simp [T,tz,lift]
  have sep (x : K) (h : ∀ y, T (x*y)=0) : x=0 := by
    apply tr.nondegenerate; intro y; have e := h y
    cases v : tr.bit (x*y)
    · rfl
    · dsimp [T,lift] at e; rw [v,if_pos rfl] at e; exact False.elim (Field.zero_ne_one e.symm)
  have sums (zs : List (Int × Int)) (x y : K) :
      sumL zs (fun ij => T (t*A.T ij.1 x*A.T ij.2 y)) =
        T (sumL zs (fun ij => t*A.T ij.1 x*A.T ij.2 y)) := by
    induction zs with
    | nil => exact zero.symm
    | cons z zs ih => rw [sumL,sumL,add,ih]
  have bound := sigma_poly_ker_dim_le_deg g _ (kasami_welch_degree_six f A t ht).1 rad
    (nd.sublist List.filter_sublist) (by
      intro x hx
      have hh : ∀ y∈xs, tr.bit (polarValue f A t x y)=false := of_decide_eq_true (List.mem_filter.mp hx).2
      apply (trace_polar_kernel f A T add zero (fun j z => congrArg lift (tr.invariant j z)) sep t x ht).mp
      intro y; rw [sums]; change lift (tr.bit (polarValue f A t x y))=0
      rw [hh y (full y)]; rfl)
  obtain ⟨p,pairs⟩ := (traceAlternating f A tr two t).rank_factor xs nd (full _) (fun _ _ _ _ => full _)
  change 2^(2*p)*rad.length=xs.length at pairs
  rw [card] at pairs
  have h6 := Nat.mul_le_mul_left (2^(2*p)) bound
  rw [pairs,← Nat.pow_add] at h6
  have six := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h6
  have five : n ≤ 2*p+5 := by omega
  have h5 := Nat.pow_le_pow_of_le (by decide : 1<2) five
  rw [← pairs,Nat.pow_add] at h5
  exact ⟨Nat.le_of_mul_le_mul_left h5 (Nat.two_pow_pos _),p,pairs,by omega⟩

theorem kasami_welch_rank (f : CubicFamily) {g : BinaryGenerator K} (A : GeneratorPowers g)
    (t : K) (ht : t≠0) (rad : List K) (nd : rad.Nodup)
    (ker : ∀ x∈rad, (f.adjoint A.T t).eval g x = 0)
    (n rank d : Nat) (card : rad.length=2^d) (nullity : rank+d=n)
    (odd : n%2=1) (alternatingRank : rank%2=0) : rad.length ≤ 64 ∧ n-5 ≤ rank := by
  have h := sigma_poly_ker_dim_le_deg g _ (kasami_welch_degree_six f A t ht).1 rad nd ker
  refine ⟨h,?_⟩
  rw [card] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  omega


theorem frobenius_power {g : BinaryGenerator K} (A : GeneratorPowers g)
    (sq : ∀ x, A.T 1 x=x*x) (s : Nat) (x : K) : A.T (s : Int) x=x^(2^s) := by
  induction s with
  | zero => simp only [Int.natCast_zero,A.zero,Nat.pow_zero,Semiring.pow_one]
  | succ s ih =>
    rw [Int.natCast_succ,Int.add_comm,← A.comp,sq,ih,Nat.pow_succ,Nat.mul_two,Semiring.pow_add]

theorem kasami_monomial {g : BinaryGenerator K} (A : GeneratorPowers g)
    (sq : ∀ x, A.T 1 x=x*x) (x : K) : cubicValue CubicFamily.kasami.indices A.T x = x^13 := by
  change A.T 0 x*A.T (2:Nat) x*A.T (3:Nat) x=_
  rw [A.zero,frobenius_power A sq,frobenius_power A sq]
  have e : x^1*x^4*x^8=x^13 := by rw [← Semiring.pow_add,← Semiring.pow_add]
  simpa only [Semiring.pow_one] using e

private theorem welch_square_index {g : BinaryGenerator K} (A : GeneratorPowers g) (s : Nat)
    (period : ∀ x, A.T (2*(s:Int)+1) x=x) (x : K) : A.T (-2*(s:Int)) x=A.T 1 x := by
  have e := congrArg (A.T (-2*(s:Int))) (period x)
  rw [A.comp,show -2*(s:Int)+(2*s+1)=1 by omega] at e; exact e.symm

def welchGenerator {g : BinaryGenerator K} (A : GeneratorPowers g)
    (sq : ∀ x, A.T 1 x=x*x) (s : Nat) (period : ∀ x, A.T (2*(s:Int)+1) x=x) :
    BinaryGenerator K where
  S := A.T s
  add := A.add s
  mul := A.mul s
  one := A.unit s
  nz := fun _ h => A.nonzero s h
  fixed x hx := by
    have back := congrArg (A.T (-(s:Int))) hx
    rw [A.comp,show -(s:Int)+s=0 by omega,A.zero] at back
    have e : A.T (-2*(s:Int)) x=x := by
      rw [show -2*(s:Int)= -s + -(s:Int) by omega,← A.comp,← back,← back]
    rw [welch_square_index A s period,sq] at e
    rcases Field.of_mul_eq_zero (show x*(x-1)=0 by grind) with h|h
    · exact Or.inl h
    · exact Or.inr (by grind)

def welchPowers {g : BinaryGenerator K} (A : GeneratorPowers g)
    (sq : ∀ x, A.T 1 x=x*x) (s : Nat) (period : ∀ x, A.T (2*(s:Int)+1) x=x) :
    GeneratorPowers (welchGenerator A sq s period) where
  T i := A.T (i*s)
  zero x := by rw [Int.zero_mul,A.zero]
  next x := by rw [Int.one_mul]; rfl
  comp i j x := by rw [A.comp,Int.add_mul]
  add i := A.add _
  mul i := A.mul _
  unit i := A.unit _

theorem welch_monomial {g : BinaryGenerator K} (A : GeneratorPowers g)
    (sq : ∀ x, A.T 1 x=x*x) (s : Nat) (period : ∀ x, A.T (2*(s:Int)+1) x=x) (x : K) :
    cubicValue CubicFamily.welch.indices (welchPowers A sq s period).T x = x^(2^s+3) := by
  change A.T (0*s) x*A.T (-2*(s:Int)) x*A.T (1*s) x=_
  rw [Int.zero_mul,A.zero,welch_square_index A s period,sq,Int.one_mul,
    frobenius_power A sq,Semiring.pow_add,Semiring.pow_succ,Semiring.pow_two]; grind

end CharacterSumProofs.Separation
