import CharacterSumProofs.Finite
import CharacterSumProofs.Coordinates

namespace CharacterSumProofs
open Lean.Grind
open scoped Classical

private theorem odd_residues (n : Nat) (odd : n%2=1) : (2^n-1)%5=1 ∨ (2^n-1)%5=2 := by
  have periodic (k : Nat) : 2^(4*k)%5=1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]
  have hr : n = 4*(n/4)+1 ∨ n = 4*(n/4)+3 := by omega
  rcases hr with h|h
  all_goals
    have hp := congrArg (fun t => 2^t) h
    rw [Nat.pow_add] at hp
    have := periodic (n/4)
    have := Nat.two_pow_pos (4*(n/4))
    simp only [Nat.reducePow] at hp
    omega

theorem kasami_gcd_five (n : Nat) (odd : n%2=1) : Nat.gcd 5 (2^n-1)=1 := by
  rw [Nat.gcd_rec]
  rcases odd_residues n odd with h|h <;> rw [h] <;> decide

/-- A cyclic group is written in generator-exponent coordinates modulo its order. -/
theorem kasami_fifth_bijection (n : Nat) (odd : n%2=1) :
    let m := 2^n-1
    ∃ j : Nat, ∀ x : Fin m, (j*((5*x.val)%m))%m=x.val ∧ (5*((j*x.val)%m))%m=x.val := by
  intro m
  have inv : ∃ j k, 5*j=k*m+1 := by
    rcases odd_residues n odd with h|h
    · exact ⟨(4*m+1)/5,4, by dsimp [m] at *; omega⟩
    · exact ⟨(2*m+1)/5,2, by dsimp [m] at *; omega⟩
  obtain ⟨j,k,h⟩ := inv
  refine ⟨j, fun x => ?_⟩
  have he : 5*j*x.val=x.val+(k*x.val)*m := by rw [h]; grind
  have he' : j*(5*x.val)=5*j*x.val := by grind
  simp only [Nat.mul_mod_mod, he', ← Nat.mul_assoc, he, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt x.isLt, and_self]

/-- Transport the exponent-coordinate bijection through a cyclic generator. -/
theorem kasami_cyclic_fifth_root {G : Type} (n : Nat) (odd : n%2=1)
    (gen : Fin (2^n-1) → G) (log : G → Fin (2^n-1))
    (leftInv : ∀ i, log (gen i)=i) (rightInv : ∀ g, gen (log g)=g)
    (fifth : G → G) (law : ∀ i : Fin (2^n-1), ∀ j : Fin (2^n-1),
      j.val=(5*i.val)%(2^n-1) → fifth (gen i)=gen j) :
    ∃ root : G → G, (∀ g, root (fifth g)=g) ∧ ∀ g, fifth (root g)=g := by
  have hp : 0<2^n-1 := by
    cases n with
    | zero => contradiction
    | succ j => have := Nat.two_pow_pos j; rw [Nat.pow_succ]; omega
  let scale (k : Nat) (i : Fin (2^n-1)) : Fin (2^n-1) :=
    ⟨(k*i.val)%(2^n-1), Nat.mod_lt _ hp⟩
  obtain ⟨j,hj⟩ := kasami_fifth_bijection n odd
  have fifthGen (i) := law i (scale 5 i) rfl
  refine ⟨fun g => gen (scale j (log g)),?_,?_⟩
  · intro g
    have image : fifth g=gen (scale 5 (log g)) := (congrArg fifth (rightInv g).symm).trans (fifthGen _)
    change gen (scale j (log (fifth g)))=g
    rw [image,leftInv, show scale j (scale 5 (log g))=log g from Fin.ext (hj _).1, rightInv]
  · intro g; rw [fifthGen,show scale 5 (scale j (log g))=log g from Fin.ext (hj _).2,rightInv]

def bitWeight (n : Nat) : Nat := if hz : n=0 then 0 else n%2+bitWeight (n/2)
termination_by n
decreasing_by omega

theorem kasami_exponents : 5*13=65 ∧ 65=2^6+2^0 ∧ 5=2^2+2^0 ∧
    bitWeight 65=2 ∧ bitWeight 5=2 := by simp [bitWeight]

/-- An exhaustive enumeration with multiplicity one. -/
structure Universe (K : Type) where
  elems : List K
  distinct : elems.Nodup
  full : ∀ x, x ∈ elems

namespace Universe
variable {K : Type} [DecidableEq K] (D : Universe K)

theorem pick {R} [CommRing R] (s : K) (f : K → R) : sumL D.elems (fun x => if x=s then f x else 0) = f s := by
  rw [Sum.select_list _ D.distinct, if_pos (D.full s)]

theorem translate {R} [CommRing R] [CommRing K] (a : K) (f : K → R) :
    sumL D.elems (fun x => f (x+a)) = sumL D.elems f := by
  calc
    _ = sumL D.elems (fun x => sumL D.elems (fun y => if y=x+a then f y else 0)) :=
      Sum.congr _ fun x => (D.pick (x+a) f).symm
    _ = _ := by
      rw [Sum.swap]; apply Sum.congr; intro y
      have eqv (x : K) : y=x+a ↔ x=y-a := by constructor <;> intro h <;> grind
      simp only [eqv]
      exact D.pick (y-a) (fun _ => f y)

end Universe

/-- Scalar orthogonality from one nontrivial translation of each nonzero frequency. -/
theorem field_orthogonal {K : Type} [DecidableEq K] [CommRing K] (D : Universe K)
    (χ : K → Int) (addχ : ∀ a b, χ (a+b)=χ a*χ b) (unitχ : χ 0=1)
    (nondeg : ∀ a : K, a ≠ 0 → ∃ b, χ (a*b) = -1) (a : K) :
    sumL D.elems (fun u => χ (a*u)) = if a=0 then (D.elems.length : Int) else 0 := by
  split
  · rename_i h; subst a
    simp [Semiring.zero_mul, unitχ, Sum.const]; rfl
  · rename_i h
    obtain ⟨b,hb⟩ := nondeg a h
    have trn := D.translate b (fun x => χ (a*x))
    simp only [Semiring.left_distrib, addχ, hb] at trn
    have f (x : K) : χ (a*x)*(-1) = -1*χ (a*x) := by omega
    simp only [f, Sum.mul] at trn
    omega

theorem character_orthogonality {K R : Type} [DecidableEq K] [CommRing K] [CommRing R]
    (D : Universe K) (χ : K → R) (addχ : ∀ a b, χ (a+b)=χ a*χ b) (unitχ : χ 0=1)
    (domain : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (nondeg : ∀ a : K, a≠0 → ∃ b, χ (a*b) ≠ 1) (a : K) :
    sumL D.elems (fun u => χ (a*u))=if a=0 then OfNat.ofNat D.elems.length else 0 := by
  split
  · rename_i h; subst a; simp [Semiring.zero_mul,unitχ,Sum.const,Semiring.mul_one]
  · rename_i h; obtain ⟨b,hb⟩ := nondeg a h
    have eqn := D.translate b (fun x => χ (a*x))
    have trn (x : K) : χ (a*(x+b))=χ (a*b)*χ (a*x) := by rw [Semiring.left_distrib,addχ]; grind
    simp only [trn,Sum.mul] at eqn
    rcases domain (χ (a*b)-1) (sumL D.elems (fun u => χ (a*u))) (by grind) with e|e
    · exfalso; apply hb; grind
    · exact e

def sumV {K R} [CommRing R] (D : Universe K) : (r : Nat) → ((Fin r → K) → R) → R
  | 0, f => f Fin.elim0
  | r+1, f => sumL D.elems (fun a => sumV D r (fun x => f (cons a x)))

private theorem sumV_mul {K R} [CommRing R] (D : Universe K) (r) (c : R) (f : (Fin r → K) → R) :
    sumV D r (fun x => c*f x) = c*sumV D r f := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumV, ih, Sum.mul]

private theorem vector_character {K R} [CommRing R] [CommRing K] (D : Universe K) (χ : K → R)
    (unitχ : χ 0=1) (addχ : ∀ a b, χ (a+b)=χ a*χ b) {r} (g : Fin r → K → K) :
    sumV D r (fun x => χ (coordSum (fun i => g i (x i)))) =
      prodC (fun i => sumL D.elems (fun a => χ (g i a))) := by
  induction r with
  | zero => exact unitχ
  | succ r ih =>
    simp only [sumV, coordSum, prodC, cons_zero, cons_succ, addχ, sumV_mul, ih]
    rw [CommSemiring.mul_comm]
    rw [← Sum.mul]
    apply Sum.congr; intro x; grind

private theorem double_character {K R} [CommRing R] [CommRing K] (D : Universe K) (χ : K → R)
    (unitχ : χ 0=1) (addχ : ∀ a b, χ (a+b)=χ a*χ b) {r} (g : Fin r → K → K → K) :
    sumV D r (fun v => sumV D r (fun u => χ (coordSum (fun i => g i (v i) (u i))))) =
      prodC (fun i => sumL D.elems (fun b => sumL D.elems (fun a => χ (g i b a)))) := by
  simp only [vector_character D χ unitχ addχ]
  have sep {s} (f : Fin s → K → R) : sumV D s (fun v => prodC (fun i => f i (v i))) =
      prodC (fun i => sumL D.elems (f i)) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [sumV, prodC, cons_zero, cons_succ, sumV_mul, ih]
      rw [CommSemiring.mul_comm, ← Sum.mul]; apply Sum.congr; intro x; grind
  exact sep (fun i b => sumL D.elems (fun a => χ (g i b a)))

private theorem one_leaf {K R} [CommRing R] [DecidableEq K] [CommRing K] (D : Universe K) (χ : K → R)
    (unitχ : χ 0=1) (addχ : ∀ a b, χ (a+b)=χ a*χ b)
    (domain : ∀ a b : R, a*b=0 → a=0 ∨ b=0) (nondeg : ∀ a : K, a≠0 → ∃ b, χ (a*b) ≠ 1)
    (inv : K → K) (inverse : ∀ z, z≠0 → z*inv z=1) (z a b : K) :
    sumL D.elems (fun v => sumL D.elems (fun u => χ (b*v+(z*v+a)*u))) =
      if z=0 then (if a=0 ∧ b=0 then (OfNat.ofNat (α:=R) D.elems.length)^2 else 0)
      else OfNat.ofNat (α:=R) D.elems.length * χ ((-inv z)*(a*b)) := by
  simp only [addχ, Sum.mul, character_orthogonality D χ addχ unitχ domain nondeg]
  split
  · rename_i hz; subst z
    simp only [Semiring.zero_mul, AddCommMonoid.zero_add]
    by_cases ha : a=0
    · subst a
      simp only [if_true, true_and]
      have eqn (v : K) : χ (b*v)*OfNat.ofNat (α:=R) D.elems.length = OfNat.ofNat (α:=R) D.elems.length*χ (b*v) := by grind
      simp only [eqn, Sum.mul, character_orthogonality D χ addχ unitχ domain nondeg]; split <;> grind
    · simp [ha, Sum.const,Semiring.mul_zero]
  · rename_i hz
    have hi := inverse z hz
    have equiv (v : K) : z*v+a=0 ↔ v=(-inv z)*a := by
      constructor
      · intro h; have := congrArg (fun t => inv z*t) h; grind
      · intro h; grind
    have term (v : K) : χ (b*v)*(if z*v+a=0 then (OfNat.ofNat (α:=R) D.elems.length) else 0) =
        if v=(-inv z)*a then OfNat.ofNat (α:=R) D.elems.length*χ (b*v) else 0 := by simp only [equiv v]; split <;> grind
    simp only [term, D.pick]
    congr 2; grind

theorem coord_add {K} [CommRing K] {r} (f g : Fin r → K) :
    coordSum (fun i => f i+g i) = coordSum f+coordSum g := by
  induction r with
  | zero => simp [coordSum, Semiring.add_zero]
  | succ r ih => simp only [coordSum, ih]; grind

theorem coord_scale {K} [CommRing K] {r} (c : K) (f : Fin r → K) :
    coordSum (fun i => c*f i) = c*coordSum f := by
  induction r with
  | zero => simp [coordSum, Semiring.mul_zero]
  | succ r ih => simp only [coordSum, ih]; grind

private theorem prod_gate {R} [CommRing R] {r} (p : Fin r → Prop) [DecidablePred p] (c : R) :
    prodC (fun i => if p i then c else 0) = if ∀ i, p i then c^r else 0 := by
  induction r with
  | zero => simp [prodC,Semiring.pow_zero]
  | succ r ih =>
    have eqv : (∀ i, p i) ↔ p 0 ∧ ∀ i : Fin r, p i.succ := ⟨fun h => ⟨h 0, fun i => h _⟩,
      fun ⟨h,g⟩ i => Fin.cases h g i⟩
    simp only [prodC, eqv, Semiring.pow_succ]
    rw [ih (fun i : Fin r => p i.succ)]
    by_cases hp : p 0 <;> by_cases ht : ∀ i : Fin r, p i.succ <;> simp [hp,ht] <;> grind

private theorem prod_character {K R} [CommRing R] [CommRing K] (χ : K → R) (unitχ : χ 0=1)
    (addχ : ∀ a b, χ (a+b)=χ a*χ b) {r} (f : Fin r → K) :
    prodC (fun i => χ (f i)) = χ (coordSum f) := by
  induction r with
  | zero => exact unitχ.symm
  | succ r ih => simp only [prodC, coordSum, ih, addχ]

def leafPhase {K} [CommRing K] {r} (f : K → K) (γ z : K) (α β u v : Fin r → K) :=
  f z + γ*z + z*coordSum (fun i => u i*v i) +
    coordSum (fun i => α i*u i) + coordSum (fun i => β i*v i)

theorem field_leaf_elimination {K R} [CommRing R] [DecidableEq K] [CommRing K] (D : Universe K)
    (χ : K → R) (unitχ : χ 0=1) (addχ : ∀ a b, χ (a+b)=χ a*χ b)
    (domain : ∀ a b : R, a*b=0 → a=0 ∨ b=0) (nondeg : ∀ a : K, a≠0 → ∃ b, χ (a*b) ≠ 1)
    (inv : K → K) (inverse : ∀ z, z≠0 → z*inv z=1)
    {r} (f : K → K) (γ : K) (α β : Fin r → K) :
    let q : R := OfNat.ofNat D.elems.length
    let c := coordSum (fun i => α i*β i)
    sumL D.elems (fun z => sumV D r (fun v => sumV D r (fun u => χ (leafPhase f γ z α β u v)))) =
      q^r*((if (∀ i, α i=0 ∧ β i=0) then q^r*χ (f 0) else 0) +
        sumL D.elems (fun z => if z=0 then 0 else χ (f z + γ*z + (-inv z)*c))) := by
  intro q c
  let single := fun z => if (∀ i, α i=0 ∧ β i=0) then q^r*χ (f z) else 0
  have point (z : K) :
      sumV D r (fun v => sumV D r (fun u => χ (leafPhase f γ z α β u v))) =
      q^r*((if z=0 then single z else 0) + (if z=0 then 0 else χ (f z+γ*z+(-inv z)*c))) := by
    have regroup (u v : Fin r → K) : leafPhase f γ z α β u v =
        f z+γ*z+coordSum (fun i => β i*v i+(z*v i+α i)*u i) := by
      have factors (i) : β i*v i+(z*v i+α i)*u i = β i*v i+(z*(u i*v i)+α i*u i) := by grind
      simp only [leafPhase, factors, coord_add, coord_scale]; grind
    simp only [regroup, addχ (f z+γ*z), sumV_mul]
    rw [double_character D χ unitχ addχ (fun i v u => β i*v+(z*v+α i)*u)]
    simp only [one_leaf D χ unitχ addχ domain nondeg inv inverse]
    by_cases hz : z=0
    · subst z
      simp only [if_true, single, Semiring.mul_zero, Semiring.add_zero]
      rw [prod_gate (fun i => α i=0 ∧ β i=0) ((OfNat.ofNat (α:=R) D.elems.length)^2)]
      have e (x : R) : (x^2)^r=x^r*x^r := by
        rw [show x^2=x*x by grind, CommSemiring.mul_pow]
      split <;> simp only [q,e] <;> grind
    · simp only [hz, if_false, AddCommMonoid.zero_add, prod_mul, prod_const, prod_character χ unitχ addχ,
        coord_scale]
      dsimp only [q,c]; grind
  simp only [point, Sum.mul, Sum.add, D.pick, single]

theorem trilinear_leaf_elimination {K} [DecidableEq K] [CommRing K] (D : Universe K)
    (χ : K → Int) (unitχ : χ 0=1) (addχ : ∀ a b, χ (a+b)=χ a*χ b)
    (nondeg : ∀ a : K, a≠0 → ∃ b, χ (a*b) = -1) (two : (2:K)=0)
    (inv : K → K) (inverse : ∀ z, z≠0 → z*inv z=1)
    {r} (f : K → K) (γ : K) (α β : Fin r → K) :
    let q : Int := D.elems.length
    let c := coordSum (fun i => α i*β i)
    sumL D.elems (fun z => sumV D r (fun v => sumV D r (fun u => χ (leafPhase f γ z α β u v)))) =
      q^r*((if (∀ i, α i=0 ∧ β i=0) then q^r*χ (f 0) else 0) +
        sumL D.elems (fun z => if z=0 then 0 else χ (f z + γ*z + inv z*c))) := by
  have domain (a b : Int) (eqn : a*b=0) : a=0 ∨ b=0 := Int.mul_eq_zero.mp eqn
  have nd (a : K) (ha : a≠0) : ∃ b, χ (a*b)≠1 := by
    obtain ⟨b,h⟩ := nondeg a ha; exact ⟨b,by omega⟩
  have minus (z : K) : -inv z=inv z := by grind
  have castSize : OfNat.ofNat (α:=Int) D.elems.length=(D.elems.length:Int) := rfl
  simpa only [minus, castSize] using field_leaf_elimination D χ unitχ addχ domain nd inv inverse f γ α β

/-- The paper's normalized twist has trivial character at the origin. -/
theorem normalized_singular_term {K} [CommRing K] (χ : K → Int) (hc : χ 0=1)
    (f : K → K) (hf : f 0=0) (q : Int) (r : Nat) :
    q^r*χ (f 0)=q^r := by simp [hf,hc]

theorem trilinear_leaf_normalized {K} [DecidableEq K] [CommRing K] (D : Universe K)
    (χ : K → Int) (unitχ : χ 0=1) (addχ : ∀ a b, χ (a+b)=χ a*χ b)
    (nondeg : ∀ a : K, a≠0 → ∃ b, χ (a*b) = -1) (two : (2:K)=0)
    (inv : K → K) (inverse : ∀ z, z≠0 → z*inv z=1)
    {r} (f : K → K) (hf : f 0=0) (γ : K) (α β : Fin r → K) :
    let q : Int := D.elems.length
    let c := coordSum (fun i => α i*β i)
    sumL D.elems (fun z => sumV D r (fun v => sumV D r (fun u => χ (leafPhase f γ z α β u v)))) =
      q^r*((if (∀ i, α i=0 ∧ β i=0) then q^r else 0) +
        sumL D.elems (fun z => if z=0 then 0 else χ (f z + γ*z + inv z*c))) := by
  simpa only [hf,unitχ,Int.mul_one] using
    trilinear_leaf_elimination D χ unitχ addχ nondeg two inv inverse f γ α β

/-- F₂, one leaf pair, constant twist one and zero Fourier labels. -/
theorem unnormalized_leaf_counterexample :
    let K := [false,true]
    sumL K (fun z => sumL K (fun v => sumL K (fun u =>
      if true ^^ (z && u && v) then (-1:Int) else 1))) = -6 ∧
    (2 : Int)*(2-1) ≠ -6 := by decide

/-- Finite Markov bound. Each entry is a remaining cost and its probability mass. -/
theorem block_markov (law : List (Nat × Rat)) (m : Nat)
    (nonnegative : ∀ p ∈ law, 0 ≤ p.2) :
    (m : Rat)*sumL law (fun p => if m ≤ p.1 then p.2 else 0) ≤
      sumL law (fun p => (p.1 : Rat)*p.2) := by
  induction law with
  | nil => simp [sumL]
  | cons a xs ih =>
    have hmass := nonnegative a (by simp)
    have tail := ih (fun p hp => nonnegative p (by simp [hp]))
    simp only [sumL]
    by_cases h : m ≤ a.1
    · rw [if_pos h]
      have h' : (m : Rat) ≤ (a.1 : Rat) := by exact_mod_cast h
      have term := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h' hmass
      grind
    · rw [if_neg h]
      have ha : (0:Rat) ≤ a.1 := by exact_mod_cast Nat.zero_le a.1
      have term := Lean.Grind.OrderedRing.mul_nonneg ha hmass
      grind

/-- TV on a finite output space is the supremum over event discrepancies.
The bound holds over any linearly ordered commutative ring. -/
theorem rejection_tv_cutoff {Ω R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] (live : Nat → R) (start : live 0 ≤ 1)
    (half : ∀ j, 2*live (j+1) ≤ live j) (B : Nat)
    (exactLaw capped finished : (Ω → Prop) → R)
    (coupling : ∀ E, 0 ≤ exactLaw E-finished E ∧ exactLaw E-finished E ≤ live B ∧
                     0 ≤ capped E-finished E ∧ capped E-finished E ≤ live B) :
    ∀ E, (2:R)^B*(exactLaw E-capped E) ≤ 1 ∧ (2:R)^B*(capped E-exactLaw E) ≤ 1 := by
  have positive (n : Nat) : (0:R) ≤ 2^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; exact OrderedRing.ofNat_nonneg 1
    | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih (OrderedRing.ofNat_nonneg 2)
  have geom (j : Nat) : (2:R)^j*live j ≤ 1 := by
    induction j with
    | zero => simpa only [Semiring.pow_zero, Semiring.one_mul] using start
    | succ j ih =>
      have pos := positive j
      have step := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (half j) pos
      rw [Lean.Grind.Semiring.pow_succ]; grind
  intro E
  obtain ⟨ha,hb,hc,hd⟩ := coupling E
  have pos := positive B
  have a := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
    (show exactLaw E-capped E ≤ live B by grind) pos
  have b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
    (show capped E-exactLaw E ≤ live B by grind) pos
  have := geom B
  exact ⟨by grind,by grind⟩

end CharacterSumProofs
