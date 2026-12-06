import Init

namespace CharacterSumProofs.Carry

def weighted : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, e => e 0 + 2 * @weighted n (fun i => e i.succ)

def Steps {n : Nat} (e : Fin n → Int) (h : Fin (n+1) → Int) : Prop :=
  ∀ i, h i.castSucc + e i = 2 * h i.succ

theorem telescope {n : Nat} (e : Fin n → Int) (a b : Int) :
    (∃ h, h 0 = a ∧ h (Fin.last n) = b ∧ Steps e h) ↔
      a + weighted e = 2^n * b := by
  induction n generalizing a with
  | zero =>
    constructor
    · rintro ⟨h, ha, hb, _⟩
      change h 0 = b at hb
      simp [weighted, ← ha, hb]
    · intro eqn
      refine ⟨fun _ => b, ?_, rfl, fun i => Fin.elim0 i⟩
      simpa [weighted, eq_comm] using eqn
  | succ n ih =>
    let tail := fun (i : Fin n) => e i.succ
    constructor
    · rintro ⟨h, ha, hb, step⟩
      have eqn := (ih tail (h (0 : Fin (n+1)).succ)).mp
        ⟨fun i => h i.succ, rfl, hb, fun i => step i.succ⟩
      have head := step 0
      change h 0 + e 0 = _ at head
      change a + (e 0 + 2*weighted tail) = _
      rw [Int.pow_succ]; grind
    · intro eqn
      let mid := 2^n*b - weighted tail
      obtain ⟨g, hg, hb, steps⟩ := (ih tail mid).mpr (by dsimp [mid]; omega)
      refine ⟨(fun i : Fin (n+2) => Fin.cases a g i), rfl, ?_, ?_⟩
      · exact hb
      · unfold Steps
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change a + e 0 = 2 * g 0
          change a + (e 0 + 2*weighted tail) = _ at eqn
          rw [Int.pow_succ] at eqn
          rw [hg]; dsimp [mid]; grind
        · exact steps j

def Closed {n : Nat} (e : Fin n → Int) (h : Fin (n+1) → Int) : Prop :=
  h (Fin.last n) = h 0 ∧ Steps e h

theorem cyclic_carry_iff {n : Nat} (e : Fin n → Int) :
    (2^n-1 : Int) ∣ weighted e ↔ ∃ h, Closed e h := by
  constructor
  · rintro ⟨a, eqn⟩
    obtain ⟨h, ha, hb, hs⟩ := (telescope e a a).mpr (by grind)
    exact ⟨h, hb.trans ha.symm, hs⟩
  · rintro ⟨h, hc, hs⟩
    have := (telescope e (h 0) (h 0)).mp ⟨h,rfl,hc,hs⟩
    exact ⟨h 0, by grind⟩

private theorem modulus_pos {n : Nat} (hn : n > 0) : 0 < (2^n-1 : Int) := by
  cases n with
  | zero => contradiction
  | succ n => have := Int.pow_pos (by decide : (0:Int)<2) (m := n); rw [Int.pow_succ]; omega

theorem carry_origin {n : Nat} (hn : n > 0) {e : Fin n → Int} {h} (hh : Closed e h) :
    h 0 = weighted e / (2^n-1) := by
  have eqn := (telescope e (h 0) (h 0)).mp ⟨h,rfl,hh.1,hh.2⟩
  have he : weighted e = h 0 * (2^n-1) := by grind
  rw [he, Int.mul_ediv_cancel _ (Int.ne_of_gt (modulus_pos hn))]

theorem cyclic_carry_unique {n : Nat} (hn : n > 0) {e : Fin n → Int} {h g}
    (hh : Closed e h) (hg : Closed e g) : h = g := by
  funext i
  induction i using Fin.induction with
  | zero => rw [carry_origin hn hh, carry_origin hn hg]
  | succ j ih => have := hh.2 j; have := hg.2 j; omega

private theorem weighted_bounds {n : Nat} (e : Fin n → Int) (L U : Int)
    (he : ∀ i, L ≤ e i ∧ e i ≤ U) :
    (2^n-1)*L ≤ weighted e ∧ weighted e ≤ (2^n-1)*U := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have := ih (fun i => e i.succ) (fun i => he i.succ)
    have := he 0
    simp only [weighted, Int.pow_succ]
    grind

theorem cyclic_carry_bounds {n : Nat} (hn : n > 0) {e : Fin n → Int} {h}
    (hh : Closed e h) (L U : Int) (he : ∀ i, L ≤ e i ∧ e i ≤ U) :
    ∀ i, L ≤ h i ∧ h i ≤ U := by
  intro i
  induction i using Fin.induction with
  | zero =>
    have eqn := (telescope e (h 0) (h 0)).mp ⟨h,rfl,hh.1,hh.2⟩
    have hw : weighted e = (2^n-1)*h 0 := by grind
    have hb := weighted_bounds e L U he
    rw [hw] at hb
    exact ⟨Int.le_of_mul_le_mul_left hb.1 (modulus_pos hn),
      Int.le_of_mul_le_mul_left hb.2 (modulus_pos hn)⟩
  | succ j ih => have := he j; have := hh.2 j; omega

def Fold (s : Nat) (X Y h k : Int) : Prop :=
  X+h = 2^s*k ∧ Y+k = 2^(s+1)*h

private theorem fold_mod (s : Nat) : (2:Int)^(2*s+1) = 2^s*2^(s+1) := by
  rw [← Int.pow_add]; congr 1; omega

theorem folded_welch_carry_iff (s : Nat) (X Y : Int) :
    (2^(2*s+1)-1 : Int) ∣ X+2^s*Y ↔ ∃ h k, Fold s X Y h k := by
  rw [fold_mod]
  constructor
  · rintro ⟨h, eqn⟩
    exact ⟨h,2^(s+1)*h-Y, by constructor <;> grind⟩
  · rintro ⟨h,k,hx,hy⟩
    exact ⟨h, by grind⟩

theorem folded_welch_unique {s : Nat} {X Y h k h' k' : Int}
    (p : Fold s X Y h k) (p' : Fold s X Y h' k') : h=h' ∧ k=k' := by
  obtain ⟨hx,hy⟩ := p
  obtain ⟨hx',hy'⟩ := p'
  have eqn : (2^(2*s+1)-1)*h = (2^(2*s+1)-1)*h' := by rw [fold_mod]; grind
  have same := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (modulus_pos (n := 2*s+1) (by omega))) eqn
  exact ⟨same, by grind⟩

theorem folded_welch_telescope {s : Nat} (x y : Fin s → Int) (h k : Int) :
    Fold s (weighted x) (weighted y) h k ↔
      (∃ H, H 0 = h ∧ H (Fin.last s) = k ∧ Steps x H) ∧
      (∃ K, K 0 = k ∧ K (Fin.last s) = 2*h ∧ Steps y K) := by
  rw [telescope, telescope]
  simp only [Fold, Int.pow_succ]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> grind

end CharacterSumProofs.Carry
