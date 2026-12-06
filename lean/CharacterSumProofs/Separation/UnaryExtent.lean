import CharacterSumProofs.Separation.UnaryExtent.Polar
import CharacterSumProofs.Separation.UnaryExtent.Correlation

namespace CharacterSumProofs.Separation
open Lean.Grind
open scoped Classical

variable {K : Type} [Field K] {g : BinaryGenerator K}

def fieldDiff (f : K → K) (a x : K) := f (x+a)-f x

theorem scaled_third_difference (f : CubicFamily) (A : GeneratorPowers g) (b d h w x : K) :
    let C := fun z => b*cubicValue f.indices A.T z
    fieldDiff (fieldDiff (fieldDiff C d) (d*h)) (d*w) x =
      polarValue f A (b*cubicValue f.indices A.T d) h w := by
  dsimp only [fieldDiff,cubicValue,polarValue,sixPairs,sumL]
  simp only [A.add,A.mul]
  grind only

theorem trace_difference (A : GeneratorPowers g) (tr : BinaryTrace A) (x y : K) :
    tr.bit (x-y) = (tr.bit y ^^ tr.bit x) := by
  have t := tr.add (x-y) y
  rw [show x-y+y=x by grind] at t
  generalize tr.bit (x-y)=a at *; generalize tr.bit x=b at *; generalize tr.bit y=c at *
  revert t; cases a <;> cases b <;> cases c <;> decide

structure FieldCoordinates (K : Type) [Field K] (n : Nat) where
  val : Bits n → K
  add : ∀ x y, val (bx x y)=val x+val y
  inj : ∀ {x y}, val x=val y → x=y
  onto : ∀ z, ∃ x, val x=z

private theorem cube_distinct (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    apply List.nodup_append.mpr
    have each (b : Bool) : ((cube n).map (cons b)).Nodup :=
      List.pairwise_map.mpr (ih.imp (fun ne eq => ne (cons_eq.mp eq).2))
    refine ⟨each false,each true,?_⟩
    intro x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (cons_eq.mp eq).1

private theorem cube_full {n} (x : Bits n) : x∈cube n := by
  induction n with
  | zero => simp [cube,show x=Fin.elim0 from funext fun i => i.elim0]
  | succ n ih =>
    have tail := ih (fun i => x i.succ)
    rw [← cons_eta x]
    cases x 0 <;> simp [cube,tail]

private theorem filter_mass {α : Type} (xs : List α) (f : α → Bool) :
    sumL xs (fun x => if f x then (1:Int) else 0) = ((xs.filter f).length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [sumL,h,ih] <;> omega

/-- A quadratic stabilizer sign has vanishing third binary differences. -/
def QuadraticSign {n} (q : Bits n → Bool) :=
  ∀ a h w x, diff (diff (diff q a) h) w x=false

private theorem diff_xor {n} (f q : Bits n → Bool) (a x : Bits n) :
    diff (fun y => f y ^^ q y) a x = (diff f a x ^^ diff q a x) := by
  simp only [diff,Bool.xor_assoc,Bool.xor_left_comm]

theorem cubic_field_derivative {n} (E : FieldCoordinates K n) (A : GeneratorPowers g)
    (tr : BinaryTrace A) (f : CubicFamily) (b : K) (q : Bits n → Bool) (hq : QuadraticSign q)
    (a h w x : Bits n) (H W : K) (hH : E.val h=E.val a*H) (hW : E.val w=E.val a*W) :
    let phase := fun z => tr.bit (b*cubicValue f.indices A.T (E.val z)) ^^ q z
    diff (diff (diff phase a) h) w x =
      tr.bit (polarValue f A (b*cubicValue f.indices A.T (E.val a)) H W) := by
  intro phase
  let C := fun z => b*cubicValue f.indices A.T z
  have pull (P : K → K) (a x : Bits n) : diff (fun z => tr.bit (P (E.val z))) a x =
      tr.bit (fieldDiff P (E.val a) (E.val x)) := by rw [fieldDiff,trace_difference]; simp [diff,E.add]
  have dx (v) : diff phase a v = (tr.bit (fieldDiff C (E.val a) (E.val v)) ^^ diff q a v) := by
    dsimp only [phase]; rw [diff_xor,pull C]
  have dh (v) : diff (diff phase a) h v =
      (tr.bit (fieldDiff (fieldDiff C (E.val a)) (E.val h) (E.val v)) ^^ diff (diff q a) h v) := by
    rw [show diff phase a = _ from funext dx,diff_xor,pull]
  rw [show diff (diff phase a) h = _ from funext dh,diff_xor,pull,hq,Bool.xor_false,hH,hW]
  exact congrArg tr.bit (scaled_third_difference f A b (E.val a) H W (E.val x))


private theorem direction_radical {n} (E : FieldCoordinates K n) (A : GeneratorPowers g)
    (tr : BinaryTrace A) (two : (2:K)=0) (f : CubicFamily) (b : K) (hb : b≠0)
    (q : Bits n → Bool) (hq : QuadraticSign q) (odd : n%2=1) (a : Bits n) (ha : E.val a≠0) :
    let phase := fun z => tr.bit (b*cubicValue f.indices A.T (E.val z)) ^^ q z
    ∃ rad : Bits n → Bool,
      sumL (cube n) (fun h => if rad h then (1:Int) else 0) ≤ 32 ∧
      ∀ h, rad h=false → ∃ w, ∀ x, diff (diff phase a) h (bx x w) = !(diff (diff phase a) h x) := by
  classical
  intro phase
  let d := E.val a
  let T := b*cubicValue f.indices A.T d
  have ht : T≠0 := by
    have nz (i) := A.nonzero i ha
    dsimp only [T,cubicValue,d]; intro h
    rcases Field.of_mul_eq_zero h with h|h
    · exact hb h
    · rcases Field.of_mul_eq_zero h with h|h
      · exact (Field.of_mul_eq_zero h).elim (nz _) (nz _)
      · exact nz _ h
  let rescale := fun h => E.val h/d
  have recover (h) : d*rescale h=E.val h := by rw [CommSemiring.mul_comm]; exact Field.div_mul_cancel ha
  have onto (y : K) : ∃ w, rescale w=y := by
    obtain ⟨w,e⟩ := E.onto (y*d)
    refine ⟨w,?_⟩; dsimp [rescale]; rw [e,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel ha,Semiring.mul_one]
  let xs := (cube n).map rescale
  have full (y : K) : y∈xs := by
    obtain ⟨w,e⟩ := onto y; exact List.mem_map.mpr ⟨w,cube_full _,e⟩
  have nd : xs.Nodup := List.pairwise_map.mpr ((cube_distinct n).imp (fun ne eq =>
    ne (E.inj (by rw [← recover,← recover,eq]))))
  let F := traceAlternating f A tr two T
  let p := fun z => decide (∀ y∈xs, F.B z y=false)
  let rad := fun h => p (rescale h)
  have rank := (kasami_welch_polar_rank f A tr two T ht xs nd full n (by simp [xs]) odd).1
  refine ⟨rad,?_,?_⟩
  · rw [filter_mass]
    change ((xs.filter p).length : Nat) ≤ 32 at rank
    dsimp only [xs] at rank
    rw [List.filter_map,List.length_map] at rank
    exact Int.ofNat_le.mpr rank
  · intro h hh
    have notRad : ¬ ∀ y∈xs, F.B (rescale h) y=false := by
      intro e; change decide _ = false at hh; rw [decide_eq_true e] at hh; contradiction
    obtain ⟨v,on⟩ : ∃ v, F.B (rescale h) v=true := by
      apply Classical.byContradiction; intro e; apply notRad; intro y _
      cases h : F.B (rescale _) y <;> first | rfl | exact False.elim (e ⟨y,h⟩)
    obtain ⟨w,hw⟩ := onto v
    refine ⟨w,fun x => ?_⟩
    have deriv := cubic_field_derivative E A tr f b q hq a h w x (rescale h) (rescale w)
      (recover _).symm (recover _).symm
    rw [hw] at deriv
    change diff (diff (diff phase a) h) w x = F.B (rescale h) v at deriv
    rw [on] at deriv
    change (_ ^^ _) = true at deriv
    revert deriv; cases diff (diff phase a) h x <;> cases diff (diff phase a) h (bx x w) <;> decide

/-- For every affine chart and every quadratic test on an odd-degree cubic
component, this is F ≤ 2^(-n)+2^(-m), n=2m+5, after clearing 2^(n+k).
No derivative rank or character-sum estimate appears among the hypotheses. -/
theorem kasami_welch_affine_fidelity {m k c : Nat} (E : FieldCoordinates K (2*m+5))
    (A : GeneratorPowers g) (tr : BinaryTrace A) (two : (2:K)=0) (f : CubicFamily)
    (b : K) (hb : b≠0) (q : Bits (2*m+5) → Bool) (hq : QuadraticSign q)
    (embed dir : Bits k → Bits (2*m+5)) (V : Rows c (2*m+5)) (s : Bits c)
    (chart : ∀ P : Bits (2*m+5) → Int, sumL (cube k) (fun x => P (embed x)) =
      sumL (cube (2*m+5)) (fun x => if act V x=s then P x else 0))
    (shift : ∀ x a, embed (bx x a)=bx (embed x) (dir a))
    (inj : ∀ a, a≠zeroBits k → E.val (dir a)≠0) :
    let phase := fun z => tr.bit (b*cubicValue f.indices A.T (E.val z)) ^^ q z
    let t := sumL (cube k) (fun x => binarySign (phase (embed x)))
    t*t ≤ (2:Int)^k * (1+2^(m+5)) := by
  classical
  intro phase
  let result := fun a (h : a≠zeroBits k) =>
    direction_radical E A tr two f b hb q hq (by omega) (dir a) (inj a h)
  let rad := fun a => if h : a≠zeroBits k then Classical.choose (result a h) else fun _ => false
  apply unary_cubic_fidelity_bound phase embed dir V s chart shift rad ((2:Int)^(m+5))
    (Int.le_of_lt (Int.pow_pos (by decide)))
  · intro a ha
    rw [show rad a=Classical.choose (result a ha) from dif_pos ha]
    have p := (Classical.choose_spec (result a ha)).1
    rw [← (unary_odd_rank_scale m).1]
    exact Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt (Int.pow_pos (by decide)))
  · intro a ha
    rw [show rad a=Classical.choose (result a ha) from dif_pos ha]
    exact (Classical.choose_spec (result a ha)).2


theorem quadratic_xor {n} {a b : Bits n → Bool} (ha : QuadraticSign a) (hb : QuadraticSign b) :
    QuadraticSign (fun x => a x ^^ b x) := by
  intro d h w x
  have e : diff (fun z => a z ^^ b z) d = fun z => diff a d z ^^ diff b d z :=
    funext (diff_xor a b d)
  rw [e,show diff (fun z => diff a d z ^^ diff b d z) h = _ from funext (diff_xor _ _ h),
    diff_xor,ha,hb]; rfl

theorem kasami_welch_stabilizer_fidelity {m k c : Nat} (E : FieldCoordinates K (2*m+5))
    (A : GeneratorPowers g) (tr : BinaryTrace A) (two : (2:K)=0) (f : CubicFamily)
    (b : K) (hb : b≠0) (q l : Bits (2*m+5) → Bool) (hq : QuadraticSign q) (hl : QuadraticSign l)
    (embed dir : Bits k → Bits (2*m+5)) (V : Rows c (2*m+5)) (s : Bits c)
    (chart : ∀ P : Bits (2*m+5) → Int, sumL (cube k) (fun x => P (embed x)) =
      sumL (cube (2*m+5)) (fun x => if act V x=s then P x else 0))
    (shift : ∀ x a, embed (bx x a)=bx (embed x) (dir a))
    (inj : ∀ a, a≠zeroBits k → E.val (dir a)≠0) :
    let raw := fun x => binarySign (tr.bit (b*cubicValue f.indices A.T (E.val (embed x))) ^^ q (embed x))
    let re := sumL (cube k) (fun x => if l (embed x) then 0 else raw x)
    let im := sumL (cube k) (fun x => if l (embed x) then raw x else 0)
    re*re+im*im ≤ (2:Int)^k*(1+2^(m+5)) := by
  intro raw re im
  have plus : re+im=sumL (cube k) raw := by
    dsimp only [re,im]; rw [← Sum.add]; apply Sum.congr; intro x; cases l (embed x) <;> simp
  let realPhase := fun z => tr.bit (b*cubicValue f.indices A.T (E.val z))
  have minus : re-im = sumL (cube k) (fun x => binarySign (realPhase (embed x) ^^ (q (embed x) ^^ l (embed x)))) := by
    rw [show re-im=re+(-1)*im by omega]
    dsimp only [re,im]; rw [← Sum.mul,← Sum.add]; apply Sum.congr; intro x
    change (if l (embed x) then 0 else binarySign (realPhase (embed x) ^^ q (embed x)))+
      -1*(if l (embed x) then binarySign (realPhase (embed x) ^^ q (embed x)) else 0)=_
    cases l (embed x) <;> cases q (embed x) <;> cases realPhase (embed x) <;> decide
  rcases real_target_real_stabilizer re im with left|right
  · rw [plus] at left
    exact Int.le_trans left (kasami_welch_affine_fidelity E A tr two f b hb q hq embed dir V s chart shift inj)
  · rw [minus] at right
    exact Int.le_trans right (kasami_welch_affine_fidelity E A tr two f b hb _ (quadratic_xor hq hl)
      embed dir V s chart shift inj)

/-- For n=2m+5, every exact decomposition has squared one-norm at least
2^(m−1). The finite fidelity numerator can also be kept without this rounding. -/
theorem unary_exponential_extent {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (m : Nat) (F l : R)
    (fidelity : (2:R)^(2*m+5)*F ≤ 1+(2:R)^(m+5)) (decomp : 1 ≤ F*(l*l)) :
    (2:R)^m ≤ 2*(l*l) := by
  have factor : (2:R)^(2*m+5)=2^m*2^(m+5) := by rw [← Semiring.pow_add]; congr 1; omega
  have pos (k : Nat) : (1:R) ≤ 2^k := by
    have h := pow_mono_exp (show (1:R) ≤ 2 by grind) (Nat.zero_le k)
    rwa [Semiring.pow_zero] at h
  have t := OrderedRing.mul_le_mul_of_nonneg_right fidelity (sq_nonneg l)
  have u := OrderedRing.mul_le_mul_of_nonneg_left decomp (pow_nn (show (0:R) ≤ 2 by grind) (2*m+5))
  have z := OrderedRing.mul_le_mul_of_nonneg_right (pos (m+5)) (sq_nonneg l)
  rw [factor] at t u
  apply Classical.byContradiction; intro e
  have h := OrderedRing.mul_lt_mul_of_pos_right (show 2*(l*l) < (2:R)^m by grind)
    (show 0 < (2:R)^(m+5) by have := pos (m+5); grind)
  grind

end CharacterSumProofs.Separation
