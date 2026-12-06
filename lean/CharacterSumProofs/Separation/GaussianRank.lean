import CharacterSumProofs.Separation.ExtentCore

namespace CharacterSumProofs.Separation
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

/-- Flatten the Hermitian matrices into their real and imaginary coordinates.
The Euclidean pairing is the Hilbert–Schmidt pairing in these coordinates. -/
theorem approx_gaussian_rank_lower_bound {ι : Type} (xs : List ι) (P ρ : ι → R)
    (r B D M η δ : R) (hm : 0 < M) (hd : 0 < 1-δ*δ)
    (capture : 1-δ*δ ≤ sumL xs (fun i => P i*ρ i))
    (dimension : sumL xs (fun i => P i*P i) ≤ r*B)
    (purity : M*sumL xs (fun i => ρ i*ρ i) ≤ D+M*η) :
    (1-δ*δ)*(1-δ*δ)*M ≤ r*B*(D+M*η) := by
  have cs := dot_cauchy xs P ρ
  have cap := sq_mono (show 0 ≤ 1-δ*δ by grind) capture
  have nn := sum_nonneg xs (fun i => ρ i*ρ i) (fun i _ => sq_nonneg _)
  have pp := sum_nonneg xs (fun i => P i*P i) (fun i _ => sq_nonneg _)
  have h := OrderedRing.mul_le_mul_of_nonneg_right dimension nn
  have t := OrderedRing.mul_le_mul_of_nonneg_right
    (show (1-δ*δ)*(1-δ*δ) ≤ r*B*sumL xs (fun i => ρ i*ρ i) by grind) (show 0 ≤ M by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left purity (show 0 ≤ r*B by grind)
  grind

theorem majorana_binomial_ratio (W p : Nat) : 2^p * C8.binom W p ≤ C8.binom (2*W) p := by
  induction W generalizing p with
  | zero => cases p <;> simp [C8.binom]
  | succ w ih =>
    cases p with
    | zero => simp [C8.binom]
    | succ p =>
      have mono : C8.binom (2*w) p ≤ C8.binom (2*w+1) p := by
        cases p <;> simp [C8.binom]
      have a := ih p
      have b := ih (p+1)
      rw [show 2*(w+1)=2*w+1+1 by omega]
      change 2^(p+1)*(C8.binom w p + C8.binom w (p+1)) ≤
        C8.binom (2*w+1) p + (C8.binom (2*w) p + C8.binom (2*w) (p+1))
      rw [Nat.mul_add]
      have e : 2^(p+1)*C8.binom w p = (2^p*C8.binom w p)*2 := by rw [Nat.pow_succ]; ac_rfl
      omega

def binomBall (W : Nat) : Nat → Nat
  | 0 => C8.binom W 0
  | p+1 => binomBall W p + C8.binom W (p+1)

theorem majorana_ball_ratio (W p : Nat) (cap : binomBall W p ≤ (p+1)*C8.binom W p) :
    2^p * binomBall W p ≤ (p+1)*binomBall (2*W) p := by
  have last : C8.binom (2*W) p ≤ binomBall (2*W) p := by cases p <;> simp [binomBall]
  have h := Nat.mul_le_mul_left (2^p) cap
  have j := Nat.mul_le_mul_left (p+1) (Nat.le_trans (majorana_binomial_ratio W p) last)
  grind

private theorem binom_step_identity (W p : Nat) :
    (p+1)*C8.binom W (p+1)+p*C8.binom W p = W*C8.binom W p := by
  induction W generalizing p with
  | zero => cases p <;> simp [C8.binom]
  | succ W ih =>
    cases p with
    | zero => have h := ih 0; simp [C8.binom] at h ⊢; omega
    | succ p =>
      have a := ih p; have b := ih (p+1)
      change (p+1+1)*(C8.binom W (p+1)+C8.binom W (p+1+1))+
        (p+1)*(C8.binom W p+C8.binom W (p+1)) = (W+1)*(C8.binom W p+C8.binom W (p+1))
      grind

theorem majorana_half_ball_ratio (W p : Nat) (half : 2*p ≤ W) :
    2^p * binomBall W p ≤ (p+1)*binomBall (2*W) p := by
  apply majorana_ball_ratio
  induction p with
  | zero => simp [binomBall]
  | succ p ih =>
    have e := binom_step_identity W p
    have h := Nat.mul_le_mul_right (C8.binom W p) (show p+1+p ≤ W by omega)
    have mul : (p+1)*C8.binom W p ≤ (p+1)*C8.binom W (p+1) := by
      rw [Nat.add_mul] at h; omega
    have next := Nat.le_of_mul_le_mul_left mul (Nat.succ_pos p)
    have b := Nat.mul_le_mul_left (p+1) next
    have prev := ih (by omega)
    rw [binomBall,Nat.succ_mul]; omega

theorem schmidt_rank_ge_inv_purity {ι : Type} (xs : List ι) (p : ι → R)
    (norm : sumL xs p = 1) :
    1 ≤ OfNat.ofNat xs.length * sumL xs (fun i => p i*p i) := by
  have h := dot_cauchy xs (fun _ => 1) p
  simpa only [Semiring.one_mul, norm, Sum.const, Semiring.mul_one] using h

end CharacterSumProofs.Separation
