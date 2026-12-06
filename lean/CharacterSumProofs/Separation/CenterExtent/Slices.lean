import CharacterSumProofs.Separation.CenterExtent.Pauli

namespace CharacterSumProofs.Separation
open Lean.Grind
open scoped Classical
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]


private theorem slice_endpoints {α : Type} (xs : List α) (nd : xs.Nodup) (a : α → R)
    (H N D T : R) (hH : 0 < H) (sq : H*H=N) (width : D=OfNat.ofNat xs.length)
    (cap : ∀ z ∈ xs, a z ≤ N)
    (pair : ∀ z ∈ xs, ∀ w ∈ xs, z ≠ w → a z*a w ≤ N)
    (first : D*H ≤ T) (last : N+D-1 ≤ T) : sumL xs a ≤ T := by
  classical
  by_cases small : ∀ z ∈ xs, a z ≤ H
  · have := sum_mono xs a (fun _ => H) small
    rw [Sum.const, ← width] at this; grind
  · obtain ⟨z,hz,large⟩ : ∃ z ∈ xs, H < a z := by
      apply Classical.byContradiction; intro e; apply small; intro x hx
      have hn : ¬ H < a x := fun t => e ⟨x,hx,t⟩
      grind
    let x := a z
    have diag := sum_mono xs (fun w => x*a w)
      (fun w => N + (if w=z then x*x-N else 0)) (by
        intro w hw; split
        · rename_i e; subst w; dsimp only [x]; grind
        · have := pair z hz w hw (by grind); dsimp only [x]; grind)
    rw [Sum.mul,Sum.add,Sum.const,← width,Sum.select_list xs nd z (fun _ => x*x-N),
      if_pos hz] at diag
    have hi : x ≤ N := cap z hz
    have lo : H ≤ x := by grind
    have secant := OrderedRing.mul_nonneg (show 0 ≤ x-H by grind) (show 0 ≤ N-x by grind)
    have upper : x*x - T*x + (D-1)*N ≤ 0 := by
      by_cases slope : 0 ≤ N+H-T
      · have p := OrderedRing.mul_le_mul_of_nonneg_right hi slope
        have q := OrderedRing.mul_le_mul_of_nonneg_right last (show 0 ≤ N by grind)
        grind
      · have p := OrderedRing.mul_le_mul_of_nonneg_right lo (show 0 ≤ T-N-H by grind)
        have q := OrderedRing.mul_le_mul_of_nonneg_right first (show 0 ≤ H by grind)
        have t := congrArg (D*·) sq
        grind
    apply Classical.byContradiction; intro e
    have p := OrderedRing.mul_lt_mul_of_pos_left (show T < sumL xs a by grind) (show 0 < x by grind)
    grind

/-- q is the positive square root of two. H=q^k and N=2^k,
where k=rn, so q^(s z) represents the exact half-integer power. -/
theorem center_slice_sum_bound {α : Type} (xs : List α) (nd : xs.Nodup) (s : α → Nat)
    (k j : Nat) (hk : 2 ≤ k) (hj : j ≤ k) (card : xs.length=2^j)
    (cap : ∀ z ∈ xs, s z ≤ k+k)
    (pair : ∀ z ∈ xs, ∀ w ∈ xs, z ≠ w → s z+s w ≤ k+k)
    (q : R) (hq : 0 ≤ q) (root : q*q=2) :
    let total := sumL xs (fun z => q^(s z))
    total*total ≤ ((2:R)^k*(2:R)^k)*(2:R)^j := by
  have one : 1 ≤ q := le_of_sq_le hq (by grind)
  have square (m : Nat) : q^m*q^m=(2:R)^m := by
    induction m with
    | zero => simp only [Semiring.pow_zero]; grind
    | succ m ih =>
      rw [Semiring.pow_succ,Semiring.pow_succ (2:R)]
      calc _ = (q^m*q^m)*(q*q) := by grind
           _ = _ := by rw [ih,root]
  let H := q^k
  let N := (2:R)^k
  let D := (2:R)^j
  let d := q^j
  have hH : 2 ≤ H := by
    have := pow_mono_exp one hk; simpa only [Semiring.pow_two,root] using this
  have hD : 1 ≤ d := by
    have := pow_mono_exp one (Nat.zero_le j); simpa only [Semiring.pow_zero] using this
  have dh : d ≤ H := pow_mono_exp one hj
  have sH : H*H=N := square k
  have sd : d*d=D := square j
  have hN : H+1 ≤ N := by
    have := OrderedRing.mul_nonneg (show 0 ≤ H-2 by grind) (show 0 ≤ H+1 by grind); grind
  have hdN := OrderedRing.mul_nonneg (show 0 ≤ d-1 by grind) (show 0 ≤ N-d-1 by grind)
  have first : D*H ≤ N*d := by
    have p := OrderedRing.mul_le_mul_of_nonneg_right dh (OrderedRing.mul_nonneg
      (show 0 ≤ H by grind) (show 0 ≤ d by grind))
    rw [← sH, ← sd]; grind
  have width : D = OfNat.ofNat xs.length := by rw [card,cast_two_pow]
  have powerCap {m} (h : m ≤ k+k) : q^m ≤ N := by
    have := pow_mono_exp one h; simpa only [Semiring.pow_add,square] using this
  have bound := slice_endpoints xs nd (fun z => q^(s z)) H N D (N*d) (by grind) sH width
    (fun z hz => powerCap (cap z hz))
    (fun z hz w hw ne => by rw [← Semiring.pow_add]; exact powerCap (pair z hz w hw ne))
    first (by grind)
  have res := sq_mono (sum_nonneg xs _ (fun z _ => pow_nn hq (s z))) bound
  change _ ≤ N*N*D; rw [← sd]; grind

theorem ccz_slice_bound {α : Type} (xs : List α) (nd : xs.Nodup) (len : xs.length=2)
    (a : α → R) (q : R) (hq : 0 < q) (root : q*q=2)
    (cap : ∀ z ∈ xs, a z ≤ 2)
    (pair : ∀ z ∈ xs, ∀ w ∈ xs, z ≠ w → a z*a w ≤ 2) : sumL xs a ≤ 3 := by
  apply slice_endpoints xs nd a q 2 2 3 hq root (by rw [len]) cap pair
  · apply le_of_sq_le (by grind)
    have := congrArg (4*·) root; grind
  · grind


/-- Pauli-coordinate form of the spectator slice calculation. The partial
trace of a stabilizer projector has signed coefficients on its unsigned
subgroup S. Testing against the graph projector picks out common labels.
Each p is the projected spectator norm, multiplied by N. -/
theorem center_projected_slices {K : Type} [Field K] {r : Nat}
    (S : List (LeafPauli K r)) (ndS : S.Nodup)
    (closed : ∀ a∈S, ∀ b∈S, a.plus b∈S)
    (zs : List K) (nd : zs.Nodup) (k j : Nat) (hk : 2 ≤ k) (hj : j ≤ k)
    (sizeS : S.length ≤ 2^(k+k)) (card : zs.length=2^j)
    (s : K → Nat) (dims : ∀ z∈zs, (LeafPauli.common S z).length=2^(s z))
    (signs : K → LeafPauli K r → R) (unit : ∀ z a, signs z a ≤ 1)
    (p : K → R) (hp : ∀ z∈zs, 0 ≤ p z)
    (trace : ∀ z∈zs, p z*p z ≤ sumL (LeafPauli.common S z) (signs z))
    (q : R) (hq : 0 ≤ q) (root : q*q=2) :
    sumL zs p * sumL zs p ≤ ((2:R)^k*(2:R)^k)*(2:R)^j := by
  have cap (z) (hz : z∈zs) : s z ≤ k+k := by
    have len : (LeafPauli.common S z).length ≤ S.length := List.length_filter_le ..
    rw [dims z hz] at len
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans len sizeS)
  have pair (z) (hz : z∈zs) (w) (hw : w∈zs) (ne : z≠w) : s z+s w ≤ k+k := by
    have h := LeafPauli.common_card_product S ndS closed z w ne
    rw [dims z hz,dims w hw,← Nat.pow_add] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans h sizeS)
  have each (z) (hz : z∈zs) : p z ≤ q^(s z) := by
    apply le_of_sq_le (pow_nn hq _)
    have h := sum_mono (LeafPauli.common S z) (signs z) (fun _ => 1) (fun a _ => unit z a)
    rw [Sum.const,Semiring.mul_one,dims z hz,cast_two_pow] at h
    have e : q^(s z)*q^(s z)=(2:R)^(s z) := by rw [← CommSemiring.mul_pow,root]
    rw [e]; exact Std.IsPreorder.le_trans _ _ _ (trace z hz) h
  exact Std.IsPreorder.le_trans _ _ _ (sq_mono (sum_nonneg zs p hp) (sum_mono zs _ _ each))
    (center_slice_sum_bound zs nd s k j hk hj card cap pair q hq root)

/-- Coherent overlap in Pauli coordinates. The signed sum on the right of
`readout` is the leaf projector trace in the common unsigned tableau. A
spectator contraction may decrease this trace. Squared fidelity is the
result divided by 2^n times D times N². -/
theorem center_tableau_fidelity {K : Type} [Field K] {r : Nat}
    (S : List (LeafPauli K r)) (ndS : S.Nodup)
    (closed : ∀ a∈S, ∀ b∈S, a.plus b∈S)
    (zs : List K) (nd : zs.Nodup) (k j : Nat) (hk : 2 ≤ k) (hj : j ≤ k)
    (sizeS : S.length ≤ 2^(k+k)) (card : zs.length=2^j)
    (s : K → Nat) (dims : ∀ z∈zs, (LeafPauli.common S z).length=2^(s z))
    (signs : K → LeafPauli K r → R) (unit : ∀ z a, signs z a ≤ 1)
    (amp bridge : K → R × R) (phase : ∀ z, normSq (bridge z)=1)
    (readout : ∀ z∈zs, normSq (amp z) ≤ sumL S
      (fun a => if a.graph z then signs z a else 0))
    (q : R) (hq : 0 ≤ q) (root : q*q=2) :
    normSq (complexSum zs (fun z => cmul (bridge z) (amp z))) ≤
      ((2:R)^k*(2:R)^k)*(2:R)^j := by
  classical
  have read (z : K) (xs : List (LeafPauli K r)) : sumL xs (fun a => if a.graph z then signs z a else 0) =
      sumL (LeafPauli.common xs z) (signs z) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases h : a.graph z <;> simp [LeafPauli.common,sumL,h,ih,AddCommMonoid.zero_add] at *
  have one (z : K) : q^(s z)*q^(s z)=(2:R)^(s z) := by rw [← CommSemiring.mul_pow,root]
  have bound := complex_sum_bound zs (fun z => cmul (bridge z) (amp z)) (fun z => q^(s z))
    (fun z _ => pow_nn hq _) (by
      intro z hz; rw [normSq_mul,phase,Semiring.one_mul,one]
      have h := readout z hz; rw [read] at h
      have t := sum_mono (LeafPauli.common S z) (signs z) (fun _ => 1) (fun a _ => unit z a)
      rw [Sum.const,Semiring.mul_one,dims z hz,cast_two_pow] at t
      exact Std.IsPreorder.le_trans _ _ _ h t)
  apply Std.IsPreorder.le_trans _ _ _ bound
  apply center_slice_sum_bound zs nd s k j hk hj card _ _ q hq root
  · intro z hz
    have h : (LeafPauli.common S z).length ≤ S.length := List.length_filter_le ..
    rw [dims z hz] at h; exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans h sizeS)
  · intro z hz w hw ne
    have h := LeafPauli.common_card_product S ndS closed z w ne
    rw [dims z hz,dims w hw,← Nat.pow_add] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans h sizeS)

/-- Uniform center outcomes and leaf normalization convert the raw slice
estimate to a squared overlap of at most 1 / 2^n. -/
theorem single_center_fidelity {F T D N : R} (dpos : 0 < D) (npos : 0 < N) (n : Nat)
    (overlap : (2:R)^n*F*(D*(N*N)) ≤ T*T) (slices : T*T ≤ (N*N)*D) :
    (2:R)^n*F ≤ 1 := by
  apply Classical.byContradiction; intro e
  have hp := OrderedRing.mul_pos dpos (OrderedRing.mul_pos npos npos)
  have := OrderedRing.mul_lt_mul_of_pos_right (show 1 < (2:R)^n*F by grind) hp
  grind

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
/-- The witness fixes a center and matches its normalized leaf state.
The equal branch normalization gives both the squared overlap and the
squared coefficient sum of the orthogonal branch expansion. -/
theorem center_branch_attainment {J : Type} (xs : List J) (c : R)
    (norm : OfNat.ofNat xs.length * (c*c) = 1) :
    OfNat.ofNat xs.length * (c*c) = 1 ∧
    sumL xs (fun _ => c)*sumL xs (fun _ => c) = OfNat.ofNat xs.length := by
  rw [Sum.const]
  have := congrArg (OfNat.ofNat (α := R) xs.length * ·) norm
  constructor <;> grind

/-- Expansion into center-tagged leaf graph states, and the actual overlap
with the stabilizer fixing the zero center and taking plus on every leaf. -/
theorem center_zero_plus_witness {n m : Nat} (graphPhase : Bits n → Bits m → C8)
    (centerPhase : Bits n → C8) (flat : ∀ y, graphPhase (zeroBits n) y=1)
    (unit : C8.conj (centerPhase (zeroBits n))*centerPhase (zeroBits n)=1) :
    (∀ z y, centerPhase z*graphPhase z y =
      sumL (cube n) (fun s => if s=z then centerPhase s*graphPhase s y else 0)) ∧
    (let a := sumL (cube n) (fun z => if z=zeroBits n then
        sumL (cube m) (fun y => centerPhase z*graphPhase z y) else 0)
     (2:C8)^n*(C8.conj a*a)=(2:C8)^(n+m)*(2:C8)^m) := by
  classical
  refine ⟨fun z y => (Sum.select z (fun s => centerPhase s*graphPhase s y)).symm,?_⟩
  rw [Sum.select (zeroBits n) (fun z => sumL (cube m) (fun y => centerPhase z*graphPhase z y))]
  simp only [flat,Semiring.mul_one,Sum.const,C8.conj_mul]
  rw [cube_length,cast_two_pow]
  have real (l : Nat) : C8.conj ((2:C8)^l)=(2:C8)^l := by
    induction l with
    | zero => rw [Semiring.pow_zero]; rfl
    | succ l ih => rw [Semiring.pow_succ,C8.conj_mul,ih]; rfl
  rw [real,Semiring.pow_add]
  calc _ = (2:C8)^n*((2:C8)^m*(2:C8)^m)*(C8.conj (centerPhase (zeroBits n))*centerPhase (zeroBits n)) := by grind
       _ = _ := by rw [unit]; grind

/-- Each nonnegative first-center slice weight multiplies a conditional
spectator overlap. A center-only unit phase preserves its absolute value. -/
theorem weighted_product_bound {J : Type} (xs : List J) (w a : J → R)
    (q₁ q₂ : R) (hw : ∀ j ∈ xs, 0 ≤ w j) (ha : ∀ j ∈ xs, 0 ≤ a j)
    (first : sumL xs w ≤ q₁) (second : ∀ j ∈ xs, a j ≤ q₂) (h₂ : 0 ≤ q₂) :
    let t := sumL xs (fun j => w j*a j)
    t*t ≤ (q₁*q₁)*(q₂*q₂) := by
  have h := sum_mono xs (fun j => w j*a j) (fun j => q₂*w j) (by
    intro j hj
    have := OrderedRing.mul_le_mul_of_nonneg_left (second j hj) (hw j hj); grind)
  rw [Sum.mul] at h
  have hb := OrderedRing.mul_le_mul_of_nonneg_left first h₂
  have p := sq_mono (sum_nonneg xs _ (fun j hj => OrderedRing.mul_nonneg (hw j hj) (ha j hj)))
    (show sumL xs (fun j => w j*a j) ≤ q₁*q₂ by grind)
  grind


/-- Conditional second-center amplitudes need not share a phase. A Boolean
or complex center bridge is any unit scalar at each outcome. -/
theorem two_center_bridged_overlap {J : Type} (xs : List J) (w : J → R) (phase A : J → R × R)
    (q₁ q₂ : R) (nn : ∀ j∈xs, 0 ≤ w j) (first : sumL xs w ≤ q₁)
    (unit : ∀ j∈xs, normSq (phase j)=1)
    (second : ∀ j∈xs, normSq (A j) ≤ q₂*q₂) (hq : 0 ≤ q₂) :
    normSq (complexSum xs (fun j => cmul (w j,0) (cmul (phase j) (A j)))) ≤
      (q₁*q₁)*(q₂*q₂) := by
  have b := complex_sum_bound xs (fun j => cmul (w j,0) (cmul (phase j) (A j)))
    (fun j => w j*q₂) (fun j hj => OrderedRing.mul_nonneg (nn j hj) hq) (by
      intro j hj; rw [normSq_mul,normSq_mul,unit j hj,Semiring.one_mul]
      have p := OrderedRing.mul_le_mul_of_nonneg_left (second j hj) (sq_nonneg (w j))
      change (w j*w j+0*0)*normSq (A j) ≤ _; grind)
  exact Std.IsPreorder.le_trans _ _ _ b
    (weighted_product_bound xs w (fun _ => q₂) q₁ q₂ nn (fun _ _ => hq) first (fun _ _ => by grind) hq)

/-- An arbitrary Boolean bridge on the two remaining exceptional bits is a
diagonal Clifford: its four ANF coefficients determine I, Z and CZ factors. -/
theorem two_bit_bridge_clifford (f : Bool → Bool → Bool) :
    ∃ a b c d : Bool, ∀ x y, f x y = (a ^^ (b && x) ^^ (c && y) ^^ (d && x && y)) := by
  refine ⟨f false false,f true false ^^ f false false,f false true ^^ f false false,
    f true true ^^ f false true ^^ f true false ^^ f false false,?_⟩
  intro x y; cases x <;> cases y <;>
    simp [Bool.xor_left_comm,Bool.xor_comm]


/-- A center bridge agrees with a chosen Clifford correction on the support
of the tensor witness. Its overlap factors exactly. The two supports can
fix either regular center to zero. -/
theorem bridged_witness_attainment {X Y : Type} (xs : List X) (ys : List Y)
    (left : X → C8) (right : Y → C8) (bridge correction : X → Y → Bool)
    (agree : ∀ x y, left x ≠ 0 → right y ≠ 0 → bridge x y = correction x y) :
    sumL xs (fun x => sumL ys (fun y =>
      sign (bridge x y ^^ correction x y)*(left x*right y))) =
      sumL xs left * sumL ys right := by
  have cancel (x y) : sign (bridge x y ^^ correction x y)*(left x*right y)=left x*right y := by
    by_cases l : left x=0
    · rw [l,Semiring.zero_mul,Semiring.mul_zero]
    by_cases r : right y=0
    · rw [r,Semiring.mul_zero,Semiring.mul_zero]
    rw [agree x y l r,Bool.xor_self]; exact Semiring.one_mul _
  simp only [cancel,Sum.mul]
  rw [show (fun x => left x*sumL ys right)=fun x => sumL ys right*left x by funext; grind,Sum.mul]
  exact CommSemiring.mul_comm ..

/-- Exact expansion of the bridged state. For each pair of branch atoms the
residual bridge need only agree where both atoms have support. Center-tagged
atoms fix regular centers; the remaining at most two bits support a CZ correction. -/
theorem bridged_branch_decomposition {J L X Y : Type} (js : List J) (ls : List L)
    (a : J → X → C8) (b : L → Y → C8) (bridge : X → Y → Bool)
    (correction : J → L → X → Y → Bool)
    (agree : ∀ j l x y, a j x≠0 → b l y≠0 → bridge x y=correction j l x y) (x : X) (y : Y) :
    sign (bridge x y)*(sumL js (fun j => a j x)*sumL ls (fun l => b l y)) =
      sumL js (fun j => sumL ls (fun l => sign (correction j l x y)*(a j x*b l y))) := by
  have e (j l) : sign (correction j l x y)*(a j x*b l y)=sign (bridge x y)*(a j x*b l y) := by
    by_cases h : a j x=0
    · simp only [h,Semiring.zero_mul,Semiring.mul_zero]
    by_cases k : b l y=0
    · simp only [k,Semiring.mul_zero]
    rw [agree j l x y h k]
  simp only [e,Sum.mul]
  rw [show (fun j => a j x*sumL ls (fun l => b l y))=
    fun j => sumL ls (fun l => b l y)*a j x by funext; grind,Sum.mul]; grind

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem two_center_extent_cost {J L : Type} (js : List J) (ls : List L) (a : J → R) (b : L → R)
    (F₁ F₂ : R) (left : F₁*(sumL js a*sumL js a)=1) (right : F₂*(sumL ls b*sumL ls b)=1) :
    let cost := sumL js (fun j => sumL ls (fun l => a j*b l))
    (F₁*F₂)*(cost*cost)=1 := by
  dsimp only
  simp only [Sum.mul]
  rw [show (fun j => a j*sumL ls b)=fun j => sumL ls b*a j by funext; grind,Sum.mul]
  calc _ = (F₁*(sumL js a*sumL js a))*(F₂*(sumL ls b*sumL ls b)) := by grind
       _ = 1 := by rw [left,right,Semiring.one_mul]

end CharacterSumProofs.Separation
