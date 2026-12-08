import Init

namespace CharacterSumProofs.CenteredNTT

def center (x : Fin 8) : Int := if x.val < 4 then x.val else (x.val : Int) - 8

theorem center_mod (x : Fin 8) : center x % 8 = x.val := by unfold center; split <;> omega

theorem product_bound (x y : Fin 8) : (center x * center y).natAbs ≤ 16 := by
  revert x y; decide

def decode (q r : Int) : Int := if 2*r < q then r else r-q

/-- The strict doubled inequality is the open centered interval, also for odd moduli. -/
theorem recover {q S : Int} (lo : -q < 2*S) (hi : 2*S < q) :
    decode q (S % q) = S := by
  have hq : 0 < q := by omega
  by_cases h : 0 ≤ S
  · rw [Int.emod_eq_of_lt h (by omega), decode, if_pos hi]
  · have hr : S % q = S+q := by
      calc
        _ = (S+q) % q := (Int.add_emod_right ..).symm
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hr, decode, if_neg (by omega)]; omega

private theorem sum_abs_bound {n} (f : Fin n → Int) (B : Nat)
    (bound : ∀ i, (f i).natAbs ≤ B) :
    ((List.ofFn f).sum).natAbs ≤ n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Nat.succ_mul]
    have h := Int.natAbs_add_le (f 0) (List.ofFn (fun i : Fin n => f i.succ)).sum
    have ht := ih (fun i => f i.succ) (fun i => bound i.succ)
    have hh := bound 0
    omega

/-- The coefficient at slot s in a batch of b cyclic products of length p. -/
def coefficient {b p : Nat} (X Y : Fin b → Fin p → Fin 8) (s : Fin p) : Int :=
  (List.ofFn fun i => (List.ofFn fun j => center (X i j) * center (Y i (s-j))).sum).sum

theorem coefficient_bound {b p} (X Y : Fin b → Fin p → Fin 8) (s : Fin p) :
    (coefficient X Y s).natAbs ≤ 16*b*p := by
  have h := sum_abs_bound (fun i =>
    (List.ofFn fun j => center (X i j) * center (Y i (s-j))).sum) (p*16)
    (fun i => sum_abs_bound _ 16 (fun j => product_bound (X i j) (Y i (s-j))))
  simpa [coefficient, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

theorem recover_batch {b p q : Nat} (safe : 2*(16*b*p) < q)
    (X Y : Fin b → Fin p → Fin 8) (s : Fin p) :
    let S := coefficient X Y s
    decode q (S % q) = S ∧ decode q (S % q) % 8 = S % 8 := by
  intro S
  have hb : S.natAbs ≤ 16*b*p := coefficient_bound X Y s
  have hb' : (S.natAbs : Int) ≤ ((16*b*p : Nat) : Int) := by omega
  have hp := Int.le_natAbs (a := S)
  have hm := Int.le_natAbs (a := -S)
  rw [Int.natAbs_neg] at hm
  have he : decode q (S % q) = S := by apply recover <;> omega
  exact ⟨he, congrArg (· % 8) he⟩

/-- A log-depth reduction certificate for exponentiation with a fixed base. -/
def powMod (a m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | bits+1, e =>
    let u := powMod a m bits (e/2)
    ((u*u % m) * (if e%2 = 1 then a else 1)) % m

theorem powMod_eq (a m bits e : Nat) (fits : e < 2^bits) :
    powMod a m bits e = a^e % m := by
  induction bits generalizing e with
  | zero => have : e = 0 := by simpa using fits
            simp [this, powMod]
  | succ k ih =>
    rw [Nat.pow_succ] at fits
    rw [powMod, ih _ (by omega)]
    have hpow : a^e = (a^(e/2)*a^(e/2)) * a^(e%2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    rw [hpow]
    rcases (show e%2=0 ∨ e%2=1 by omega) with h | h <;>
      simp [h, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem gen4_batch :
    let q := 3221225473
    let p := 20000003
    let N := 2^26
    p = 2*10000001+1 ∧ q-1 = 3*2^30 ∧ N ∣ q-1 ∧ 2*p-1 ≤ N ∧
    16*5*p = 1600000240 ∧ (q-1)/2 = 1610612736 ∧
    16*5*p < (q-1)/2 ∧ 16*6*p > (q-1)/2 ∧ (q-1)/(32*p) = 5 := by decide

/-- Every output coefficient in a full five-product Gen 4 batch is recovered exactly. -/
theorem gen4_recover (X Y : Fin 5 → Fin 20000003 → Fin 8) (s : Fin 20000003) :
    let S := coefficient X Y s
    decode 3221225473 (S % 3221225473) = S ∧
      decode 3221225473 (S % 3221225473) % 8 = S % 8 :=
  recover_batch (q := 3221225473) (by decide) X Y s

theorem gen4_period_witnesses :
    let p := 20000003
    2^((p-1)/2) % p = 20000002 ∧ 2^((p-1)/11) % p = 6401120 ∧
    2^((p-1)/909091) % p = 4194304 ∧ 2^(p-1) % p = 1 := by
  dsimp only
  simp only [← powMod_eq 2 20000003 25 _ (by decide : (20000003-1)/2 < 2^25),
    ← powMod_eq 2 20000003 25 _ (by decide : (20000003-1)/11 < 2^25),
    ← powMod_eq 2 20000003 25 _ (by decide : (20000003-1)/909091 < 2^25),
    ← powMod_eq 2 20000003 25 _ (by decide : 20000003-1 < 2^25)]
  decide

end CharacterSumProofs.CenteredNTT
