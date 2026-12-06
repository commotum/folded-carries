import CharacterSumProofs.ParityCodes
import CharacterSumProofs.Separation.ExtentCore

namespace CharacterSumProofs.Separation
open Lean.Grind
open scoped Classical

/-- A constant eighth root on the fiber times one S gate on each unflipped bit. -/
def squareFiberPhase {n h} (U : Rows n h) (s : Bits h) (x : Bits n) :=
  prodC (fun i => if act U s i then C8.zeta else phase (C8.zeta^2) (x i))

noncomputable def fiberSize {n h} (V : Rows h n) (s : Bits h) : Int :=
  sumL (cube n) (fun x => if act V x=s then 1 else 0)

private theorem act_xor {n h} (V : Rows h n) (x a : Bits n) : act V (bx x a)=bx (act V x) (act V a) := by
  funext i
  change dot (V i) (bx x a) = _
  rw [dot_comm,dot_add]; simp only [bx,act,dot_comm (V i)]

theorem square_code_stabilizer_bound {n h} (U : Rows n h) (V : Rows h n)
    (onto : ∀ s, ∃ a, act V a=s) :
    (∀ x, prodC (fun i => squareBit (act U (act V x) i) (x i)) =
      sumL (cube h) (fun s => if s=act V x then squareFiberPhase U s x else 0)) ∧
    (∀ s, (2:Int)^h*fiberSize V s = (2:Int)^n) := by
  constructor
  · intro x; rw [Sum.select]; unfold squareFiberPhase
    apply congrArg prodC; funext i
    cases hf : act U (act V x) i
    · exact (square_flip (x i)).2
    · exact (square_flip (x i)).1
  · have same (s : Bits h) : fiberSize V s = fiberSize V (zeroBits h) := by
      obtain ⟨a,ha⟩ := onto s
      have eqn (x : Bits n) : act V (bx x a)=s ↔ act V x=zeroBits h := by
        rw [act_xor,ha]
        constructor
        · intro eq; funext i
          have e := congrFun eq i; change (act V x i ^^ s i)=s i at e
          change act V x i=false; revert e; cases act V x i <;> cases s i <;> decide
        · intro eq; rw [eq]; funext i; simp [bx,zeroBits]
      have hs := cube_shift_sum a (fun x => if act V x=s then (1:Int) else 0)
      simpa only [eqn,fiberSize] using hs.symm
    have mass : sumL (cube h) (fiberSize V) = (2:Int)^n := by
      unfold fiberSize
      rw [Sum.swap]
      have e (x : Bits n) : sumL (cube h) (fun s => if act V x=s then (1:Int) else 0)=1 := by
        simp only [eq_comm (a := act V x)]; exact Sum.select (act V x) (fun _ => (1:Int))
      simp only [e,Sum.const,Int.mul_one]; rw [cube_length,cast_two_pow]
    intro s
    rw [Sum.congr _ (fun x => same x),Sum.const,cube_length,cast_two_pow] at mass
    rwa [same s]

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
/-- Equal fiber probabilities are squared coefficients and individual squared
overlaps. The sum of their square roots gives this decomposition's one-norm. -/
theorem square_code_resources (h : Nat) (a : R) (normalized : (2:R)^h*(a*a)=1) :
    (sumL (cube h) (fun _ => a))*(sumL (cube h) (fun _ => a)) = (2:R)^h ∧
    (2:R)^h*(a*a)=1 := by
  rw [Sum.const,cube_length,cast_two_pow]
  have := congrArg ((2:R)^h * ·) normalized
  exact ⟨by grind,normalized⟩

theorem product_t_half_angle (c s q : R) (hc : 0 ≤ c) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (q2 : q*q=2) (c2 : 4*c*c=2+q) (s2 : 4*s*s=2-q) (cross : 4*c*s=q) :
    (c+s)*(c+s)=2*c*c ∧ c+s=q*c := by
  have eqn : (c+s)*(c+s)=2*c*c := by grind
  have sq : (c+s)*(c+s)=(q*c)*(q*c) := by
    rw [eqn]; have := congrArg (· * (c*c)) q2; grind
  have lo := le_of_sq_le (OrderedRing.mul_nonneg hq hc) (show (c+s)*(c+s) ≤ (q*c)*(q*c) by grind)
  have hi := le_of_sq_le (show 0 ≤ c+s by grind) (show (q*c)*(q*c) ≤ (c+s)*(c+s) by grind)
  exact ⟨eqn,by grind⟩

private theorem bit_product_bound {k} (x : Bits k) {s c : R} (hs : 0 ≤ s) (sc : s ≤ c) :
    let p := prodC (fun i => if x i then s else c)
    0 ≤ p ∧ p ≤ c^k := by
  induction k with
  | zero => simp [prodC,Semiring.pow_zero]; grind
  | succ k ih =>
    obtain ⟨ht,hb⟩ := ih (fun i => x i.succ)
    simp only [prodC,Semiring.pow_succ]
    have val : 0 ≤ (if x 0 then s else c) ∧ (if x 0 then s else c) ≤ c := by split <;> grind
    have t := OrderedRing.mul_le_mul_of_nonneg_right val.2 ht
    have u := OrderedRing.mul_le_mul_of_nonneg_left hb (show 0 ≤ c by grind)
    exact ⟨OrderedRing.mul_nonneg val.1 ht,by grind⟩

/-- Pivot coordinates range freely. The other m−k bits may be arbitrary
functions of the pivots. A phase projected onto any unit direction is ≤1. -/
theorem product_t_fidelity (k l : Nat) (rest : Bits k → Bits l) (phaseRe : Bits k → R)
    (c s inv : R) (hs : 0 ≤ s) (sc : s ≤ c) (hi : 0 ≤ inv) (angle : inv*(c+s)=c)
    (phaseCap : ∀ x, phaseRe x ≤ 1) :
    let pivot := fun x : Bits k => prodC (fun i => if x i then s else c)
    let other := fun x : Bits k => prodC (fun i => if rest x i then s else c)
    inv^k*sumL (cube k) (fun x => pivot x * other x * phaseRe x) ≤ c^(l+k) ∧
      c^l*inv^k*(c+s)^k = c^(l+k) := by
  intro pivot other
  have peak : c^l*inv^k*(c+s)^k = c^(l+k) := by
    rw [Semiring.pow_add,Semiring.mul_assoc,← CommSemiring.mul_pow,angle]
  have h := sum_mono (cube k) (fun x => pivot x*other x*phaseRe x) (fun x => c^l*pivot x) (by
    intro x _
    have p := (bit_product_bound x hs sc).1
    obtain ⟨q,hq⟩ := bit_product_bound (rest x) hs sc
    have t := OrderedRing.mul_le_mul_of_nonneg_left (phaseCap x) (OrderedRing.mul_nonneg p q)
    have u := OrderedRing.mul_le_mul_of_nonneg_left hq p
    dsimp only [pivot,other]; grind)
  have pv : sumL (cube k) pivot = (c+s)^k := by
    change sumL (cube k) (fun x => prodC (fun i => (fun (b : Bool) => if b then s else c) (x i))) = _
    rw [separable (fun _ (b : Bool) => if b then s else c)]; exact prod_const k (c+s)
  rw [Sum.mul,pv] at h
  have := OrderedRing.mul_le_mul_of_nonneg_left h (pow_nn hi k)
  exact ⟨by grind,peak⟩


theorem product_t_stabilizer_bound (k l : Nat) (rest : Bits k → Bits l) (phase : Bits k → R × R)
    (c s q inv : R) (hs : 0 ≤ s) (sc : s ≤ c) (hq : 0 ≤ q) (hi : 0 ≤ inv) (inverse : inv*q=1)
    (q2 : q*q=2) (c2 : 4*c*c=2+q) (s2 : 4*s*s=2-q) (cross : 4*c*s=q)
    (unit : ∀ x, normSq (phase x)=1) :
    let pivot := fun x : Bits k => prodC (fun i => if x i then s else c)
    let extra := fun x : Bits k => prodC (fun i => if rest x i then s else c)
    let radius := fun x => inv^k*(pivot x*extra x)
    normSq (complexSum (cube k) (fun x => cmul (radius x,0) (phase x))) ≤ (c*c)^(l+k) := by
  intro pivot extra radius
  have half := (product_t_half_angle c s q (by grind) hs hq q2 c2 s2 cross).2
  have angle : inv*(c+s)=c := by rw [half,← Semiring.mul_assoc,inverse,Semiring.one_mul]
  have nn (x : Bits k) : 0 ≤ radius x := OrderedRing.mul_nonneg (pow_nn hi k)
    (OrderedRing.mul_nonneg (bit_product_bound x hs sc).1 (bit_product_bound (rest x) hs sc).1)
  have h := complex_sum_bound (cube k) (fun x => cmul (radius x,0) (phase x)) radius (fun x _ => nn x) (by
    intro x _; rw [normSq_mul,unit,Semiring.mul_one]; dsimp only [normSq]; grind)
  have bound := (product_t_fidelity k l rest (fun _ => 1) c s inv hs sc hi angle (by intros; grind)).1
  simp only [Semiring.mul_one] at bound
  have mass : sumL (cube k) radius ≤ c^(l+k) := by dsimp only [radius]; rw [Sum.mul]; exact bound
  have t := sq_mono (sum_nonneg (cube k) radius (fun x _ => nn x)) mass
  rw [CommSemiring.mul_pow]; exact Std.IsPreorder.le_trans _ _ _ h t

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
/-- The all-zero affine point reads the peak coordinate of the positive product. -/
theorem product_t_attainment (m : Nat) (s c : R) :
    let a := prodC (fun i => if zeroBits m i then s else c)
    a*a=(c*c)^m := by
  simp only [zeroBits,Bool.false_eq_true,if_false,prod_const,CommSemiring.mul_pow]

/-- In T = α I + β S the two coefficients are complex conjugates, each
with magnitude 1/(2c). Conjugating the identity gives the inverse expansion. -/
theorem parity_t_expansion (c q half : R) (root : q*q=2) (angle : 4*c*c=2+q)
    (halves : 2*half=1) :
    let α : R × R := (half,half*(q-1))
    let β : R × R := (half,-(half*(q-1)))
    (α.1+β.1,α.2+β.2) = (1,0) ∧
    (α.1+(cmul β (0,1)).1,α.2+(cmul β (0,1)).2) = (half*q,half*q) ∧
    (2*c)*(2*c)*normSq α=1 ∧ (2*c)*(2*c)*normSq β=1 := by
  dsimp only [cmul,normSq]
  have sq : (q-1)*(q-1)=3-2*q := by grind
  have e : (2+q)*(4-2*q)=4 := by grind
  have t := congrArg (fun x : R => x*x) halves
  have n : half*half+(half*(q-1))*(half*(q-1))=half*half*(4-2*q) := by
    rw [show (half*(q-1))*(half*(q-1))=half*half*((q-1)*(q-1)) by clear t e sq halves angle root; grind, sq,
      show (4:R)-2*q=1+(3-2*q) by grind,Semiring.left_distrib,Semiring.mul_one]
  have norm : (2*c)*(2*c)*(half*half*(4-2*q))=1 := by
    calc _ = half*half*((2+q)*(4-2*q)) := by rw [← angle]; grind
         _ = 1 := by rw [e]; grind
  refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_,?_,?_⟩ <;> (try dsimp only) <;> grind

theorem extra_parity_gate_step (α β a b : R × R) (c peak : R)
    (hp : 0 ≤ peak)
    (na : (2*c)*(2*c)*normSq α=1) (nb : (2*c)*(2*c)*normSq β=1)
    (ha : normSq a ≤ peak*peak) (hb : normSq b ≤ peak*peak) :
    let z := cmul α a; let w := cmul β b
    c*c*normSq (z.1+w.1,z.2+w.2) ≤ peak*peak := by
  intro z w
  let scale (u : R × R) := (2*c*u.1,2*c*u.2)
  have law (u : R × R) : normSq (scale u)=(2*c)*(2*c)*normSq u := by dsimp [normSq,scale]; grind
  have az : normSq (scale z) ≤ peak*peak := by
    rw [law,normSq_mul,← Semiring.mul_assoc,na,Semiring.one_mul]; exact ha
  have bw : normSq (scale w) ≤ peak*peak := by
    rw [law,normSq_mul,← Semiring.mul_assoc,nb,Semiring.one_mul]; exact hb
  have t := complex_triangle_sq _ _ _ _ hp hp az bw
  change normSq ((scale z).1+(scale w).1,(scale z).2+(scale w).2) ≤ (peak+peak)*(peak+peak) at t
  dsimp only [scale,normSq] at t ⊢; grind

/-- Apply a two-Clifford expansion and its inverse at every additional odd row. -/
theorem extra_parity_bounds (e : Nat) (peak : Nat → R) (c : R) (hc : 0 ≤ c)
    (forward : ∀ i < e, c*peak (i+1) ≤ peak i)
    (backward : ∀ i < e, c*peak i ≤ peak (i+1)) :
    c^e*peak 0 ≤ peak e ∧ c^e*peak e ≤ peak 0 := by
  induction e with
  | zero => simp only [Semiring.pow_zero,Semiring.one_mul]; grind
  | succ e ih =>
    obtain ⟨lo,hi⟩ := ih (fun i h => forward i (by omega)) (fun i h => backward i (by omega))
    have a := OrderedRing.mul_le_mul_of_nonneg_left lo hc
    have b := OrderedRing.mul_le_mul_of_nonneg_left (forward e (by omega)) (pow_nn hc e)
    have d := backward e (by omega)
    rw [Semiring.pow_succ]; constructor <;> grind

end CharacterSumProofs.Separation
