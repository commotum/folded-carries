import CharacterSumProofs.CyclicCarry

/-! Signed radix closure on a twisted cycle of strands. The index `b + 1`
below allows any positive number of strands, including a single strand. -/

namespace CharacterSumProofs.MultiStrand

abbrev Vec (b : Nat) := Fin b → Int

/-- Little-endian evaluation, with no restriction on the signed digits. -/
def radix (B : Int) : {b : Nat} → Vec b → Int
  | 0, _ => 0
  | b+1, E => E 0 + B * @radix B b (fun j => E j.succ)

private def extend {b} (δ : Nat) (a : Vec (b+1)) : Vec (b+2) :=
  Fin.lastCases (2^δ * a 0) a

/-- Shift left by one strand and multiply the wrapped carry by the seam factor. -/
def theta {b} (δ : Nat) (a : Vec (b+1)) : Vec (b+1) :=
  fun j => extend δ a j.succ

def Seam {b} (h δ : Nat) (E a : Vec (b+1)) : Prop :=
  ∀ j, a j + E j = 2^h * theta δ a j

private theorem strand_telescope {b} (B : Int) (E : Vec b) (s t : Int) :
    (∃ g : Vec (b+1), g 0 = s ∧ g (Fin.last b) = t ∧
      ∀ j, g j.castSucc + E j = B * g j.succ) ↔
      s + radix B E = B^b*t := by
  induction b generalizing s with
  | zero =>
    constructor
    · rintro ⟨g,hs,ht,_⟩
      change g 0 = t at ht
      simp [radix, ← hs, ht]
    · intro eqn
      exact ⟨fun _ => t, by simpa [radix, eq_comm] using eqn, rfl, fun j => Fin.elim0 j⟩
  | succ b ih =>
    let tail : Vec b := fun j => E j.succ
    constructor
    · rintro ⟨g,hs,ht,hg⟩
      have ht' := (ih tail (g (0 : Fin (b+1)).succ)).mp
        ⟨fun j => g j.succ, rfl, ht, fun j => hg j.succ⟩
      have hh := hg 0
      change g 0 + E 0 = _ at hh
      change s + (E 0 + B * radix B tail) = _
      rw [Int.pow_succ]
      grind
    · intro eqn
      let mid := B^b*t - radix B tail
      obtain ⟨g,hg,ht,steps⟩ := (ih tail mid).mpr (by dsimp [mid]; omega)
      refine ⟨(fun i : Fin (b+2) => Fin.cases s g i), rfl, ?_, ?_⟩
      · exact ht
      intro j
      refine Fin.cases ?_ (fun k => steps k) j
      change s + E 0 = B * g 0
      change s + (E 0 + B * radix B tail) = _ at eqn
      rw [Int.pow_succ] at eqn
      rw [hg]
      dsimp [mid]
      grind

private theorem power_split (b h δ : Nat) :
    (2:Int)^(b*h+δ) = ((2:Int)^h)^b * 2^δ := by
  rw [Int.pow_add, ← Int.pow_mul, Nat.mul_comm b h]

theorem radix_eq_origin {b h δ} {E a : Vec (b+1)} (ha : Seam h δ E a) :
    radix (2^h) E = (2^((b+1)*h+δ)-1) * a 0 := by
  have eqn := (strand_telescope (2^h) E (a 0) (2^δ*a 0)).mp
    ⟨extend δ a, Fin.lastCases_castSucc 0, Fin.lastCases_last, fun j => by
      simpa only [theta, extend, Fin.lastCases_castSucc] using ha j⟩
  rw [power_split]
  grind

theorem closure_iff {b} (h δ : Nat) (E : Vec (b+1)) :
    (2^((b+1)*h+δ)-1 : Int) ∣ radix (2^h) E ↔ ∃ a, Seam h δ E a := by
  constructor
  · rintro ⟨z,hz⟩
    rw [power_split] at hz
    obtain ⟨g,hg,ht,steps⟩ := (strand_telescope (2^h) E z (2^δ*z)).mpr (by grind)
    let a : Vec (b+1) := fun j => g j.castSucc
    have extEq : extend δ a = g := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [extend, Fin.lastCases_last, ht, ← hg]
        rfl
      · exact Fin.lastCases_castSucc i
    exact ⟨a, fun j => by simpa only [theta, extEq, a] using steps j⟩
  · rintro ⟨a,ha⟩
    exact ⟨a 0, radix_eq_origin ha⟩

theorem seam_unique {b h δ} (hh : 0 < h) {E a a' : Vec (b+1)}
    (ha : Seam h δ E a) (ha' : Seam h δ E a') : a = a' := by
  have hn : 0 < (b+1)*h+δ := Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos b) hh) _
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hm : (2^((b+1)*h+δ)-1 : Int) ≠ 0 := by
    rw [hn', Int.pow_succ]
    have := Int.pow_pos (by decide : (0:Int)<2) (m := n)
    omega
  have first := Int.eq_of_mul_eq_mul_left hm ((radix_eq_origin ha).symm.trans (radix_eq_origin ha'))
  funext j
  induction j using Fin.induction with
  | zero => exact first
  | succ j ih =>
    have eqn := (ha j.castSucc).symm.trans ((congrArg (· + E j.castSucc) ih).trans (ha' j.castSucc))
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (by decide : (0:Int)<2) (m := h)))
    simpa only [theta, extend, Fin.succ_castSucc, Fin.lastCases_castSucc] using eqn

/-- Sum the column emissions with the binary place values. -/
def emitted {b h} (e : Fin h → Vec b) : Vec b :=
  fun j => Carry.weighted (fun i => e i j)

def Path {b h} (δ : Nat) (e : Fin h → Vec (b+1)) (c : Fin (h+1) → Vec (b+1)) : Prop :=
  c (Fin.last h) = theta δ (c 0) ∧ ∀ i j, c i.castSucc j + e i j = 2*c i.succ j

theorem seam_iff_path {b h δ} (e : Fin h → Vec (b+1)) (a : Vec (b+1)) :
    Seam h δ (emitted e) a ↔ ∃ c, c 0 = a ∧ Path δ e c := by
  constructor
  · intro ha
    have ex (j : Fin (b+1)) := (Carry.telescope (fun i => e i j) (a j) (theta δ a j)).mpr (ha j)
    let c := fun i j => (ex j).choose i
    have h0 : c 0 = a := funext fun j => (ex j).choose_spec.1
    refine ⟨c,h0,?_,fun i j => (ex j).choose_spec.2.2 i⟩
    rw [h0]
    exact funext fun j => (ex j).choose_spec.2.1
  · rintro ⟨c,rfl,ht,hs⟩ j
    exact (Carry.telescope (fun i => e i j) _ _).mp
      ⟨fun i => c i j,rfl,congrFun ht j, fun i => hs i j⟩

theorem path_unique {b h δ} (hh : 0 < h) {e : Fin h → Vec (b+1)} {c c'}
    (hc : Path δ e c) (hc' : Path δ e c') : c = c' := by
  have h0 := seam_unique hh ((seam_iff_path e _).mpr ⟨c,rfl,hc⟩)
    ((seam_iff_path e _).mpr ⟨c',rfl,hc'⟩)
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    funext j
    have := hc.2 i j
    have := hc'.2 i j
    have := congrFun ih j
    omega

/-- The sum of absolute coordinate values. -/
def l1 : {b : Nat} → Vec b → Int
  | 0, _ => 0
  | b+1, a => (a 0).natAbs + @l1 b (fun j => a j.succ)

private theorem l1_add {b} (x y : Vec b) :
    l1 (fun j => x j + y j) ≤ l1 x + l1 y := by
  induction b with
  | zero => simp [l1]
  | succ b ih =>
    have hi := ih (fun j => x j.succ) (fun j => y j.succ)
    have h0 := Int.natAbs_add_le (x 0) (y 0)
    simp only [l1]
    omega

private theorem l1_scale {b} (k : Int) (a : Vec b) :
    l1 (fun j => k * a j) = (k.natAbs : Int) * l1 a := by
  induction b with
  | zero => simp [l1]
  | succ b ih =>
    simp only [l1, Int.natAbs_mul, Int.natCast_mul, ih]
    grind

private theorem l1_snoc {b} (v : Vec (b+1)) :
    l1 v = l1 (fun j => v j.castSucc) + (v (Fin.last b)).natAbs := by
  induction b with
  | zero => simp [l1, Fin.last_zero]
  | succ b ih =>
    have step := ih (fun j => v j.succ)
    rw [Fin.succ_last] at step
    change (v 0).natAbs + l1 (fun j => v j.succ) =
      ((v 0).natAbs + l1 (fun j : Fin b => v j.succ.castSucc)) + _
    simpa only [Fin.succ_castSucc, Int.add_assoc, Int.add_right_inj] using
      congrArg ((v 0).natAbs + · : Int → Int) step

theorem theta_norm {b} (δ : Nat) (a : Vec (b+1)) :
    l1 (theta δ a) = l1 a + (2^δ-1)*(a 0).natAbs := by
  have eqn := l1_snoc (extend δ a)
  change (extend δ a (0 : Fin (b+1)).castSucc).natAbs + l1 (theta δ a) = _ at eqn
  simp only [extend, Fin.lastCases_castSucc, Fin.lastCases_last, Int.natAbs_mul,
    Int.natAbs_pow, Int.natCast_mul, Int.natCast_pow] at eqn
  change (a 0).natAbs + l1 (theta δ a) = l1 a + 2^δ * (a 0).natAbs at eqn
  grind

private theorem norm_step {b} {x y e : Vec b} (hs : ∀ j, x j + e j = 2*y j) :
    2*l1 y ≤ l1 x + l1 e := by
  have step := l1_add x e
  rw [funext hs, l1_scale] at step
  exact step

private theorem scalar_bound {h} (f : Fin (h+1) → Int) (K : Int)
    (hs : ∀ i : Fin h, 2*f i.succ ≤ f i.castSucc + K) :
    2^h*f (Fin.last h) ≤ f 0 + (2^h-1)*K := by
  induction h with
  | zero => simp [Fin.last_zero]
  | succ h ih =>
    have hh := hs 0
    change 2 * f (0 : Fin (h+1)).succ ≤ f 0 + K at hh
    have ht := ih (fun i => f i.succ) (fun i => hs i.succ)
    rw [Fin.succ_last] at ht
    rw [Int.pow_succ]
    grind

/-- The radix-weighted estimate before cancellation of the positive factor
`2^h - 1`. It also applies when every emission is zero. -/
theorem carry_box_estimate {b h δ K} {e : Fin h → Vec (b+1)} {c}
    (hc : Path δ e c) (he : ∀ i, l1 (e i) ≤ K) :
    2^h*l1 (c 0) ≤ l1 (c 0) + (2^h-1)*K := by
  have hs i := Int.le_trans (norm_step (hc.2 i)) (Int.add_le_add_left (he i) _)
  have bound := scalar_bound (fun i => l1 (c i)) K hs
  rw [hc.1, theta_norm] at bound
  have hδ : 0 ≤ (2^δ - 1 : Int) := by have := Int.pow_pos (by decide : (0:Int)<2) (m := δ); omega
  have hext := Int.mul_nonneg hδ (Int.natCast_nonneg (c 0 0).natAbs)
  have hpos := Int.pow_pos (by decide : (0:Int)<2) (m := h)
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hpos)) bound

theorem carry_box {b h δ K} (hh : 0 < h) {e : Fin h → Vec (b+1)} {c}
    (hc : Path δ e c) (he : ∀ i, l1 (e i) ≤ K) : ∀ i, l1 (c i) ≤ K := by
  have est := carry_box_estimate hc he
  have pos : 0 < (2^h-1 : Int) := by
    cases h with
    | zero => contradiction
    | succ h => rw [Int.pow_succ]; have := Int.pow_pos (by decide : (0:Int)<2) (m := h); omega
  have h0 : l1 (c 0) ≤ K := Int.le_of_mul_le_mul_left (by grind) pos
  intro i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih => have := norm_step (hc.2 i); have := he i; omega

theorem seam_box {b h δ K} (hh : 0 < h) {e : Fin h → Vec (b+1)} {a}
    (ha : Seam h δ (emitted e) a) (he : ∀ i, l1 (e i) ≤ K) : l1 a ≤ K := by
  obtain ⟨c,rfl,hc⟩ := (seam_iff_path e a).mp ha
  exact carry_box hh hc he 0

end CharacterSumProofs.MultiStrand
