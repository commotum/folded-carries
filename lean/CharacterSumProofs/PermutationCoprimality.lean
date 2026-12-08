import Init

namespace CharacterSumProofs.Permutation

/-- Eight is the least positive exponent of 2 giving 1 modulo 17. -/
theorem order_two_mod_seventeen :
    2^8 % 17 = 1 ∧ ∀ k : Nat, 0 < k → k < 8 → 2^k % 17 ≠ 1 := by
  have shorter : ∀ k : Fin 8, 0 < k.val → 2^k.val % 17 ≠ 1 := by decide
  exact ⟨by decide, fun k pos lt => shorter ⟨k,lt⟩ pos⟩

/-- The odd powers in that cycle run through four residues. -/
private theorem odd_pow_mod_seventeen (h : Nat) :
    let r := 2^(2*h+1) % 17
    r = 2 ∨ r = 8 ∨ r = 15 ∨ r = 9 := by
  induction h with
  | zero => decide
  | succ h ih =>
    show 2^(2*(h+1)+1) % 17 = _ ∨ _
    rw [show 2*(h+1)+1 = (2*h+1)+2 by omega, Nat.pow_add, Nat.mul_mod]
    rcases ih with e | e | e | e <;> simp [e]

private theorem odd_modulus_coprime_seventeen (h : Nat) :
    Nat.gcd 17 (2^(2*h+1)-1) = 1 := by
  rw [Nat.gcd_rec]
  have pos : 1 ≤ 2^(2*h+1) := Nat.one_le_two_pow
  rcases odd_pow_mod_seventeen h with e | e | e | e
  · rw [show (2^(2*h+1)-1)%17 = 1 by omega]; decide
  · rw [show (2^(2*h+1)-1)%17 = 7 by omega]; decide
  · rw [show (2^(2*h+1)-1)%17 = 14 by omega]; decide
  · rw [show (2^(2*h+1)-1)%17 = 8 by omega]; decide

private theorem odd_modulus_coprime_three (h : Nat) :
    Nat.gcd 3 (2^(2*h+1)-1) = 1 := by
  have e : 2^(2*h+1) % 3 = 2 := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [show 2*(h+1)+1 = (2*h+1)+2 by omega, Nat.pow_add, Nat.mul_mod, ih]
  have pos : 1 ≤ 2^(2*h+1) := Nat.one_le_two_pow
  rw [Nat.gcd_rec, show (2^(2*h+1)-1)%3 = 1 by omega]
  decide

/-- An integer polynomial Bézout certificate, followed by one small gcd. -/
private theorem of_certificate {d m c : Nat} (u v : Int)
    (cert : (d : Int)*u + (m : Int)*v = (c : Int)) (small : c.gcd m = 1) :
    d.gcd m = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro g gd gm
  have hc : (g : Int) ∣ (c : Int) := cert ▸ Int.dvd_add
    (Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr gd))
    (Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr gm))
  exact Nat.dvd_one.mp (small ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp hc) gm)

/-- Welch exponents permute the nonzero field elements in every odd width. -/
theorem welch_coprime (h : Nat) :
    Nat.gcd (2^h+3) (2^(2*h+1)-1) = 1 := by
  let q := (2 : Int)^h
  apply of_certificate (6-2*q) 1 _ (odd_modulus_coprime_seventeen h)
  rw [Int.natCast_sub Nat.one_le_two_pow, Int.natCast_add, Int.natCast_pow, Int.natCast_pow,
    show 2*h+1 = h*2+1 by omega, Int.pow_add, Int.pow_mul]
  dsimp [q]
  grind

/-- The first Niho exponent. The two polynomials in the radix have a
Bézout combination equal to 3, coprime to every odd-width modulus. -/
theorem niho_one_coprime (h : Nat) :
    Nat.gcd (2^(2*h)+2^h-1) (2^(4*h+1)-1) = 1 := by
  let q := (2 : Int)^h
  have small := odd_modulus_coprime_three (2*h)
  rw [show 2*(2*h)+1 = 4*h+1 by omega] at small
  apply of_certificate (2*q+2*q^2+4*q^3) (-(3+2*q)) _ small
  have pos : 1 ≤ 2^(2*h)+2^h := Nat.le_trans Nat.one_le_two_pow (Nat.le_add_left ..)
  rw [Int.natCast_sub pos, Int.natCast_sub Nat.one_le_two_pow, Int.natCast_add]
  simp only [Int.natCast_pow]
  rw [show 2*h = h*2 by omega, show 4*h+1 = h*4+1 by omega,
    Int.pow_add, Int.pow_mul, Int.pow_mul]
  dsimp [q]
  grind

/-- The second Niho exponent uses a different Bézout combination with
the same constant 3. -/
theorem niho_two_coprime (h : Nat) :
    Nat.gcd (2^(3*h+2)+2^(2*h+1)-1) (2^(4*h+3)-1) = 1 := by
  let q := (2 : Int)^h
  have small := odd_modulus_coprime_three (2*h+1)
  rw [show 2*(2*h+1)+1 = 4*h+3 by omega] at small
  apply of_certificate (4*q+4*q^2+8*q^3) (-(3+4*q+4*q^2)) _ small
  have pos : 1 ≤ 2^(3*h+2)+2^(2*h+1) := Nat.le_trans Nat.one_le_two_pow (Nat.le_add_left ..)
  rw [Int.natCast_sub pos, Int.natCast_sub Nat.one_le_two_pow, Int.natCast_add]
  simp only [Int.natCast_pow]
  rw [show 3*h+2 = h*3+2 by omega, show 2*h+1 = h*2+1 by omega,
    show 4*h+3 = h*4+3 by omega]
  simp only [Int.pow_add, Int.pow_mul]
  dsimp [q]
  grind

end CharacterSumProofs.Permutation
