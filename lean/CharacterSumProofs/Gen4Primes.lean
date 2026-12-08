import CharacterSumProofs.GaussianSubgroup
import CharacterSumProofs.CenteredNTT

namespace CharacterSumProofs.Gen4
open Gaussian (Prime)

/-- A block starts at 7+30i. Only eight of its thirty entries can divide a
number coprime to 30. Reducing the others would repeat checks for 2, 3 or 5. -/
private def residues : List Nat := [7,11,13,17,19,23,29,31]

private def block (n i : Nat) : Bool := residues.all fun r => n%(30*i+r) != 0

private def trial (n lo : Nat) : Nat → Bool
  | 0 => block n lo
  | bits+1 => trial n lo bits && trial n (lo+2^bits) bits

private theorem block_ok {n lo bits : Nat} (ok : trial n lo bits = true)
    {i : Nat} (lower : lo ≤ i) (upper : i < lo+2^bits) : block n i = true := by
  induction bits generalizing lo with
  | zero =>
    have eq : i = lo := by simp at upper; omega
    exact eq ▸ ok
  | succ bits ih =>
    simp only [trial, Bool.and_eq_true] at ok
    by_cases h : i < lo+2^bits
    · exact ih ok.1 lower h
    · rw [Nat.pow_succ] at upper
      exact ih ok.2 (by omega) (by omega)

private theorem prime_of_trial {n bits : Nat} (large : 2 ≤ n)
    (wheel : n%2 ≠ 0 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0)
    (covers : n < (7+30*2^bits)*(7+30*2^bits)) (ok : trial n 0 bits = true) :
    Prime n := by
  refine ⟨large, ?_⟩
  have excludes (a : Nat) (lo : 2 ≤ a) (hi : a < 7+30*2^bits) (hd : a ∣ n) : False := by
    have nondiv (c : Nat) (w : n%c ≠ 0) : a%c ≠ 0 :=
      fun e => w (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) hd))
    have h2 := nondiv 2 wheel.1
    have h3 := nondiv 3 wheel.2.1
    have h5 := nondiv 5 wheel.2.2
    have amin : 7 ≤ a := by
      apply Nat.le_of_not_gt
      intro h
      have small : ∀ j : Fin 7, 2 ≤ j.val → j.val%2 ≠ 0 → j.val%3 ≠ 0 → j.val%5 ≠ 0 → False :=
        by decide
      exact small ⟨a,h⟩ lo h2 h3 h5
    let i := (a-7)/30
    let r := (a-7)%30
    have split : a = 30*i + (r+7) := by dsimp [i,r]; omega
    have modEq (c : Nat) (hc : 30%c=0) : a%c = (r+7)%c := by
      calc a%c = (30*i+(r+7))%c := congrArg (·%c) split
           _ = (r+7)%c := by rw [Nat.add_mod, Nat.mul_mod, hc]; simp
    rw [modEq 2 (by decide)] at h2
    rw [modEq 3 (by decide)] at h3
    rw [modEq 5 (by decide)] at h5
    have allowed : ∀ j : Fin 30, (j.val+7)%2 ≠ 0 → (j.val+7)%3 ≠ 0 →
        (j.val+7)%5 ≠ 0 → j.val+7 ∈ residues := by decide
    have hr := allowed ⟨r, Nat.mod_lt _ (by decide)⟩ h2 h3 h5
    have hh : block n i = true := block_ok ok (Nat.zero_le _) (by dsimp [i]; omega)
    have test := List.all_eq_true.mp hh _ hr
    rw [←split, Nat.mod_eq_zero_of_dvd hd] at test
    contradiction
  intro d hd
  obtain ⟨e,he⟩ := hd
  by_cases dz : d = 0
  · simp [dz] at he; omega
  by_cases ez : e = 0
  · simp [ez] at he; omega
  by_cases done : d = 1
  · exact Or.inl done
  by_cases one : e = 1
  · simp [one] at he; exact Or.inr he.symm
  have dl : 7+30*2^bits ≤ d := by
    apply Nat.le_of_not_gt
    intro small
    exact excludes d (by omega) small ⟨e,he⟩
  have el : 7+30*2^bits ≤ e := by
    apply Nat.le_of_not_gt
    intro small
    exact excludes e (by omega) small ⟨d, by rw [he, Nat.mul_comm]⟩
  have := Nat.mul_le_mul dl el
  omega


theorem ntt_prime : Prime 3221225473 :=
  prime_of_trial (bits := 11) (by decide) (by decide) (by decide) (by decide)

theorem period_prime : Prime 20000003 :=
  prime_of_trial (bits := 8) (by decide) (by decide) (by decide) (by decide)

theorem eleven_prime : Prime 11 := by
  refine ⟨by decide, fun d h => ?_⟩
  have le := Nat.le_of_dvd (by decide : 0 < 11) h
  have e := Nat.mod_eq_zero_of_dvd h
  have tab : ∀ i : Fin 12, 11 % i.val = 0 → i.val = 1 ∨ i.val = 11 := by decide
  exact tab ⟨d, by omega⟩ e

theorem order_factor_prime : Prime 909091 :=
  prime_of_trial (bits := 5) (by decide) (by decide) (by decide) (by decide)

theorem period_order_factorization : 20000003-1 = 2*11*909091 := by decide

private theorem pow_multiple {p a k n : Nat} (hp : 1 < p)
    (period : a^k % p = 1) (multiple : k ∣ n) : a^n % p = 1 := by
  obtain ⟨r,rfl⟩ := multiple
  rw [Nat.pow_mul, Nat.pow_mod, period, Nat.one_pow, Nat.mod_eq_of_lt hp]

private theorem pow_gcd {p a : Nat} (hp : 1 < p) (j k : Nat)
    (hj : a^j % p = 1) (hk : a^k % p = 1) : a^(j.gcd k) % p = 1 := by
  induction j, k using Nat.gcd.induct with
  | case1 k => simpa using hk
  | case2 j k pos ih =>
    have h : a^(j*(k/j))%p = 1 := pow_multiple hp hj (Nat.dvd_mul_right ..)
    have eqn := congrArg (fun r : Nat => a^r % p) (Nat.mod_add_div k j)
    simp only [Nat.pow_add] at eqn
    rw [Nat.mul_mod, h, Nat.mul_one, Nat.mod_mod, hk] at eqn
    exact (Nat.gcd_rec j k) ▸ ih eqn hj

private theorem coprime_of_prime {p u : Nat} (hp : Prime p) (nd : ¬p ∣ u) : u.Coprime p := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2 _ (Nat.gcd_dvd_right u p) with h | h
  · exact h
  · exact (nd (h ▸ Nat.gcd_dvd_left u p)).elim

private theorem factor_period {u : Nat} (div : u ∣ 20000002) (nonunit : u ≠ 1) : 2 ∣ u ∨ 11 ∣ u ∨ 909091 ∣ u := by
  by_cases h2 : 2 ∣ u
  · exact Or.inl h2
  by_cases h11 : 11 ∣ u
  · exact Or.inr (Or.inl h11)
  by_cases hbig : 909091 ∣ u
  · exact Or.inr (Or.inr hbig)
  have two : Prime 2 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have bound := Nat.le_of_dvd (by decide : 0 < 2) hd
    rcases hd with ⟨t,ht⟩
    by_cases h : d=0
    · simp [h] at ht
    · omega
  have cop := ((coprime_of_prime two h2).mul_right (coprime_of_prime eleven_prime h11)).mul_right
    (coprime_of_prime order_factor_prime hbig)
  exact (nonunit ((Nat.gcd_eq_left div).symm.trans cop)).elim

/-- The three failed prime-factor tests certify the exact order of two.
The gcd of any two periods is a period by Euclidean division of exponents. -/
theorem period_order (k : Nat) : 2^k % 20000003 = 1 ↔ 20000002 ∣ k := by
  obtain ⟨w2,w11,wbig,wall⟩ := CenteredNTT.gen4_period_witnesses
  rw [show 20000003 - 1 = 20000002 by decide] at w2 w11 wbig wall
  let g := k.gcd 20000002
  refine ⟨fun period => ?_, pow_multiple (by decide) wall⟩
  have gen : 2^g % 20000003 = 1 := pow_gcd (p := 20000003) (a := 2) (by decide) k 20000002 period wall
  obtain ⟨u,factor⟩ := Nat.gcd_dvd_right k 20000002
  change 20000002 = g*u at factor
  by_cases done : u = 1
  · rw [done,Nat.mul_one] at factor
    exact factor.symm ▸ Nat.gcd_dvd_left k 20000002
  have ud : u ∣ 20000002 := ⟨g,by rw [factor,Nat.mul_comm]⟩
  have check (f : Nat) (hf : 0 < f) (hd : f ∣ u) : 2^(20000002/f)%20000003 = 1 := by
    obtain ⟨t,ht⟩ := hd
    have eqn : 20000002 = (g*t)*f := by rw [factor, ht, Nat.mul_assoc, Nat.mul_comm f t]
    apply pow_multiple (by decide) gen
    exact ⟨t, by conv => lhs; rw [eqn, Nat.mul_div_cancel _ hf]⟩
  rcases factor_period ud done with h | h | h
  · have := check 2 (by decide) h
    exact (by omega : False).elim
  · have := check 11 (by decide) h
    exact (by omega : False).elim
  · have := check 909091 (by decide) h
    exact (by omega : False).elim

end CharacterSumProofs.Gen4
