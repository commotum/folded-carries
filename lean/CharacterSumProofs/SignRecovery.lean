import CharacterSumProofs.DividedPowers
import CharacterSumProofs.Finite

/-! Integer-valued binomial moments, truncated Walsh sums, and the two sign registers. -/
namespace CharacterSumProofs.SignRecovery

open DividedPowers (factorial)

def falling (x : Int) : Nat → Int
  | 0 => 1
  | k+1 => (x-k)*falling x k

private theorem fall_pascal (x : Int) (k : Nat) :
    falling (x+1) (k+1) = falling x (k+1) + (k+1:Int)*falling x k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling,ih]; simp only [falling, Int.natCast_succ]; grind

private theorem factor_ne (k : Nat) : (factorial k : Int) ≠ 0 := by
  have := DividedPowers.factorial_pos k; omega

private theorem factorial_succ (k : Nat) :
    (factorial (k+1) : Int) = (k+1:Int)*(factorial k : Int) := by
  simp [factorial,Int.natCast_mul]

private theorem fall_zero (k : Nat) : falling 0 (k+1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [falling, ih,Int.mul_zero]

/-- Integrality at all integer arguments, including the negative integers. -/
theorem factorial_dvd_falling (x : Int) (k : Nat) : (factorial k : Int) ∣ falling x k := by
  induction k generalizing x with
  | zero => exact ⟨1,rfl⟩
  | succ k ih =>
    have delta (y : Int) : (factorial (k+1):Int) ∣ falling (y+1) (k+1)-falling y (k+1) := by
      obtain ⟨u,hu⟩ := ih y
      exact ⟨u,by rw [fall_pascal,factorial_succ,hu]; grind⟩
    have base : (factorial (k+1):Int) ∣ falling 0 (k+1) := by rw [fall_zero]; exact Int.dvd_zero _
    have forward (n : Nat) : (factorial (k+1):Int) ∣ falling (n:Int) (k+1) := by
      induction n with
      | zero => exact base
      | succ n hn =>
        obtain ⟨u,hu⟩ := hn
        obtain ⟨v,hv⟩ := delta n
        exact ⟨v+u,by rw [Int.natCast_succ]; grind⟩
    have backward (n : Nat) : (factorial (k+1):Int) ∣ falling (-(n:Int)) (k+1) := by
      induction n with
      | zero => simpa using base
      | succ n hn =>
        obtain ⟨u,hu⟩ := hn
        obtain ⟨v,hv⟩ := delta (-(↑(n+1):Int))
        rw [show -(↑(n+1):Int)+1 = -(n:Int) by omega] at hv
        exact ⟨u-v,by grind⟩
    cases x with
    | ofNat n => exact forward n
    | negSucc n => exact backward (n+1)

def choose (x : Int) (k : Nat) : Int := falling x k / factorial k

theorem choose_exact (x : Int) (k : Nat) : (factorial k:Int)*choose x k = falling x k := by
  rw [choose,Int.mul_ediv_cancel' (factorial_dvd_falling x k)]

private theorem choose_pascal (x : Int) (k : Nat) :
    choose (x+1) (k+1) = choose x (k+1) + choose x k := by
  apply Int.eq_of_mul_eq_mul_left (factor_ne (k+1))
  rw [Int.mul_add, choose_exact, choose_exact, fall_pascal, factorial_succ,
    Int.mul_assoc, choose_exact]

private theorem choose_zero (x : Int) : choose x 0 = 1 := by simp [choose,falling,factorial]

private theorem choose_zero_succ (k : Nat) : choose 0 (k+1) = 0 := by simp [choose,fall_zero]

def phase (x : Int) : Int := if x%2=0 then 1 else -1

private theorem phase_step (x : Int) : phase (x+1) = -phase x := by
  unfold phase; split <;> split <;> omega

/-- Sum of the terms of orders strictly below the specified precision. -/
def truncated (x : Int) : Nat → Int
  | 0 => 0
  | k+1 => truncated x k + (-2)^k * choose x k

private theorem truncate_zero (k : Nat) : truncated 0 (k+1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [truncated,ih,choose_zero_succ]; simp

private theorem truncate_step (x : Int) (k : Nat) :
    truncated (x+1) k = -truncated x k - (-2)^k * (if k=0 then 0 else choose x (k-1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [truncated,truncated,ih]
    cases k with
    | zero => simp [choose_zero]; omega
    | succ k => simp only [choose_pascal, Nat.succ_ne_zero, if_false,
                  Nat.add_sub_cancel, Int.pow_succ]; grind

private theorem minus_two_pow (k : Nat) : (-2:Int)^k = 2^k*(-1)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ (m:=(-1:Int))]; grind

/-- The parity character is the finite binomial expansion modulo every power of two. -/
theorem finite_binomial (x : Int) (k : Nat) : (2:Int)^k ∣ phase x - truncated x k := by
  let P := fun y => (2:Int)^k ∣ phase y - truncated y k
  have step (y : Int) : P (y+1) ↔ P y := by
    dsimp [P]; rw [phase_step,truncate_step,minus_two_pow]
    constructor <;> rintro ⟨u,hu⟩ <;>
      exact ⟨-u+(-1)^k*(if k=0 then 0 else choose y (k-1)), by grind⟩
  have base : P 0 := by
    cases k with
    | zero => exact Int.one_dvd _
    | succ k => change _ ∣ phase 0 - truncated 0 (k+1); rw [truncate_zero]; exact Int.dvd_zero _
  have pos (n : Nat) : P (n:Int) := by
    induction n with
    | zero => exact base
    | succ n ih => exact (step _).mpr ih
  have neg (n : Nat) : P (-(n:Int)) := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      apply (step _).mp
      simpa only [Int.natCast_succ,Int.neg_add,Int.neg_add_cancel_right] using ih
  cases x with
  | ofNat n => exact pos n
  | negSucc n => exact neg (n+1)



def moment (xs : List Int) (j : Nat) : Int := sumL xs fun x => x^j

def binomialMoment (xs : List Int) (j : Nat) : Int := sumL xs fun x => choose x j

def walsh (xs : List Int) : Int := 1 + sumL xs phase

private def mixed (xs : List Int) (s k : Nat) := sumL xs fun x => x^s * falling x k

private theorem mixed_zero (xs : List Int) (s : Nat) : mixed xs s 0 = moment xs s := by
  simp [mixed,falling,moment]

private theorem mixed_step (xs : List Int) (s k : Nat) :
    mixed xs s (k+1) = mixed xs (s+1) k - k*mixed xs s k := by
  unfold mixed
  induction xs with
  | nil => simp [sumL]
  | cons x xs ih => simp only [sumL,falling,Int.pow_succ] at *; grind

private theorem mixed_binomial (xs : List Int) (k : Nat) :
    mixed xs 0 k = (factorial k:Int)*binomialMoment xs k := by
  unfold mixed binomialMoment
  rw [← Sum.mul]; simp only [choose_exact,Int.pow_zero,Int.one_mul]

/-- The second leading coefficient of the falling factorial is minus this triangular number. -/
def pairs : Nat → Int
  | 0 => 0
  | k+1 => pairs k + k

theorem pairs_eq_binom (k : Nat) : pairs k = (C8.binom k 2 : Int) := by
  have one (n : Nat) : C8.binom n 1=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have base : C8.binom n 0=1 := by cases n <;> rfl
      change C8.binom n 0+C8.binom n 1=n+1
      omega
  induction k with
  | zero => rfl
  | succ k ih =>
    change pairs k+k=↑(C8.binom k 1+C8.binom k 2)
    rw [ih,one,Int.natCast_add,Int.add_comm]

theorem pairs_double (k : Nat) : 2*pairs (k+1) = (k+1:Int)*k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pairs]; simp only [Int.natCast_succ]; grind

def Vanishing (xs : List Int) (D : Nat) := ∀ j, 0 < j → j < D → moment xs j = 0

/-- Vanishing of the lower moments at a specified integer modulus, including modulus zero. -/
def VanishingMod (xs : List Int) (D : Nat) (M : Int) :=
  ∀ j, 0 < j → j < D → M ∣ moment xs j

private theorem mixed_top_mod {xs D M} (van : VanishingMod xs D M) (s k : Nat)
    (bound : s+k ≤ D+1) :
    M ∣ mixed xs s k - (moment xs (s+k) - pairs k * moment xs (s+k-1)) := by
  induction k generalizing s with
  | zero => simp [mixed_zero,pairs]
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih (s+1) (by omega)
    obtain ⟨v,hv⟩ := ih s (by omega)
    have err : M ∣ (k:Int)*pairs k*moment xs (s+k-1) := by
      cases k with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp [pairs]
        | succ k => exact Int.dvd_mul_of_dvd_right (van _ (by omega) (by omega))
    obtain ⟨z,hz⟩ := err
    rw [show s+1+k=s+(k+1) by omega, show s+(k+1)-1=s+k by omega] at hu
    rw [mixed_step,pairs,show s+(k+1)-1=s+k by omega]
    exact ⟨u-k*v+z,by grind⟩

private theorem mixed_top {xs D} (van : Vanishing xs D) (s k : Nat)
    (bound : s+k ≤ D+1) :
    mixed xs s k = moment xs (s+k) - pairs k * moment xs (s+k-1) := by
  have hz : VanishingMod xs D 0 := fun j p l => by rw [van j p l]; exact Int.dvd_zero _
  obtain ⟨u,hu⟩ := mixed_top_mod hz s k bound
  omega

/-- Factorial-cleared coefficients specialize at every finite precision. -/
theorem moment_expansion_mod {xs D M} (van : VanishingMod xs D M) (j : Nat) (bound : j≤D+1) :
    M ∣ (factorial j:Int)*binomialMoment xs j -
      (moment xs j-pairs j*moment xs (j-1)) := by
  simpa only [Nat.zero_add,mixed_binomial] using mixed_top_mod van 0 j (by omega)

private theorem vanishing_binomial {xs D} (van : Vanishing xs D) (k : Nat)
    (pos : 0<k) (lt : k<D) : binomialMoment xs k = 0 := by
  have h := mixed_top van 0 k (by omega)
  rw [mixed_binomial,Nat.zero_add,van k pos lt] at h
  have lower : pairs k * moment xs (k-1) = 0 := by
    by_cases one : k=1
    · subst k; simp [pairs]
    · rw [van _ (by omega) (by omega), Int.mul_zero]
  apply Int.eq_of_mul_eq_mul_left (factor_ne k)
  rw [Int.mul_zero,h,lower,Int.sub_zero]

theorem top_moments {xs D} (van : Vanishing xs D) (pos : 0<D) :
    (factorial D:Int)*binomialMoment xs D = moment xs D ∧
    (factorial (D+1):Int)*binomialMoment xs (D+1) =
      moment xs (D+1) - pairs (D+1)*moment xs D := by
  have first := mixed_top van 0 D (by omega)
  have second := mixed_top van 0 (D+1) (by omega)
  rw [mixed_binomial,Nat.zero_add] at first second
  constructor
  · by_cases one : D=1
    · subst D; simpa [pairs] using first
    · rw [van (D-1) (by omega) (by omega),Int.mul_zero,Int.sub_zero] at first; exact first
  · simpa using second

/-- The two binomial moments are the indicated integral quotients of power moments. -/
theorem moment_quotients {xs D} (van : Vanishing xs D) (pos : 0<D) :
    binomialMoment xs D = moment xs D / factorial D ∧
    binomialMoment xs (D+1) =
      (moment xs (D+1)-(C8.binom (D+1) 2:Int)*moment xs D) / factorial (D+1) := by
  rw [←pairs_eq_binom]
  obtain ⟨h,h'⟩ := top_moments van pos
  constructor
  · rw [←h, Int.mul_ediv_cancel_left _ (factor_ne D)]
  · rw [←h',Int.mul_ediv_cancel_left _ (factor_ne (D+1))]

private theorem trunc_step_sum (xs : List Int) (k : Nat) :
    sumL xs (fun x => truncated x (k+1)) =
    sumL xs (fun x => truncated x k) + (-2)^k * binomialMoment xs k := by
  simp only [truncated,Sum.add,Sum.mul,binomialMoment]

private theorem trunc_low {xs D} (van : Vanishing xs D) (k : Nat) (bound : k+1≤D) :
    sumL xs (fun x => truncated x (k+1)) = (xs.length:Int) := by
  induction k with
  | zero =>
    have h (x : Int) : truncated x 1 = 1 := by simp [truncated,choose_zero]
    simp only [h, Sum.const,Int.mul_one]; rfl
  | succ k ih =>
    rw [trunc_step_sum,ih (by omega), vanishing_binomial van _ (by omega) (by omega)]; omega

private theorem finite_sum_binomial (xs : List Int) (k : Nat) :
    (2:Int)^k ∣ sumL xs phase - sumL xs (fun x => truncated x k) := by
  induction xs with
  | nil => exact Int.dvd_zero _
  | cons x xs ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := finite_binomial x k
    exact ⟨u+v,by simp only [sumL]; grind⟩

/-- At precision D+2 the constant term vanishes, leaving exactly two binomial moments. -/
theorem walsh_truncation {xs n D} (van : Vanishing xs D) (pos : 0<D)
    (width : D+2≤n) (card : xs.length+1=2^n) :
    (2:Int)^(D+2) ∣ walsh xs - (-2)^D*(binomialMoment xs D - 2*binomialMoment xs (D+1)) := by
  obtain ⟨u,hu⟩ := finite_sum_binomial xs (D+2)
  rw [trunc_step_sum,trunc_step_sum, show D=(D-1)+1 by omega] at hu
  rw [trunc_low van _ (by omega), show D-1+1=D by omega,Int.pow_succ (n:=D)] at hu
  have len : (xs.length:Int)+1 = (2:Int)^n := by exact_mod_cast card
  have e : (2:Int)^n = 2^(D+2)*2^(n-(D+2)) := by rw [←Int.pow_add]; congr 1; omega
  refine ⟨u+2^(n-(D+2)), ?_⟩
  unfold walsh; grind

/-- Division is exact before reduction modulo four. -/
theorem normalized_sign {D : Nat} {W Q R : Int}
    (h : (2:Int)^(D+2) ∣ W - (-2)^D*(Q-2*R)) :
    W % 2^D = 0 ∧ (W / 2^D)%4 = ((-1)^D*(Q-2*R))%4 := by
  obtain ⟨u,hu⟩ := h
  rw [Int.pow_add, minus_two_pow] at hu
  have hpos : (2:Int)^D ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have he : W = 2^D*((-1)^D*(Q-2*R)+4*u) := by grind
  rw [he,Int.mul_ediv_cancel_left _ hpos,Int.mul_emod_right]
  exact ⟨rfl,by omega⟩

/-- The second register represents twice the divided moment, with its denominator cancelled. -/
theorem twice_divided {xs D} (van : Vanishing xs D) (pos : 0<D) :
    2*moment xs (D+1) / factorial (D+1) =
      2*binomialMoment xs (D+1) + D*binomialMoment xs D := by
  obtain ⟨hq,hr⟩ := top_moments van pos
  have hp := pairs_double D
  have id : 2*moment xs (D+1) = (factorial (D+1):Int)*
      (2*binomialMoment xs (D+1) + D*binomialMoment xs D) := by
    rw [factorial_succ] at hr ⊢; grind
  rw [id,Int.mul_ediv_cancel_left _ (factor_ne _)]

/-- Arbitrary representatives modulo eight give the same two output registers. -/
theorem register_recovery {D : Nat} {Q R q t : Int}
    (hq : q%8=Q%8) (ht : t%8=(2*R+D*Q)%8) :
    q%4=Q%4 ∧ ((t-D*q)%8)/2 = R%4 ∧ (((t-D*q)%8)/2)%2=R%2 := by
  have he : (t-D*q)%8=(2*R)%8 := by
    rw [Int.sub_emod,Int.mul_emod, hq,ht]
    rw [←Int.mul_emod,←Int.sub_emod]; congr 1; grind
  rw [he]; omega

private theorem sign_unit (D : Nat) : (-1:Int)^D=1 ∨ (-1:Int)^D = -1 := by
  induction D with
  | zero => exact Or.inl rfl
  | succ D ih => rw [Int.pow_succ]; omega

/-- On the three-valued spectrum the sign and the support are uniquely determined. -/
theorem decode_normalized {D : Nat} {W Q R : Int}
    (hs : (W / 2^D)%4 = ((-1)^D*(Q-2*R))%4)
    (spectrum : W=0 ∨ W=2^D ∨ W= -(2^D)) :
    let v := (Q-2*R)%4
    (v=0 ∨ v=1 ∨ v=3) ∧
    W = (if v=0 then 0 else if v=1 then (-1)^D*2^D else -((-1)^D*2^D)) ∧
    (W≠0 ↔ Q%2=1) := by
  dsimp only
  have hpos : 0 < (2:Int)^D := Int.pow_pos (by decide)
  have hneg : -(2:Int)^D / 2^D = -1 := by
    calc
      _ = (2^D*(-1:Int))/2^D := by congr 1; grind
      _ = _ := Int.mul_ediv_cancel_left _ (by omega)
  rcases sign_unit D with hsign|hsign <;> rw [hsign] at hs ⊢ <;>
    rcases spectrum with rfl|rfl|rfl <;> simp [hneg,Int.ne_of_gt hpos] at hs ⊢ <;> omega

theorem spectrum_recovery {D : Nat} {W Q R : Int}
    (h : (2:Int)^(D+2) ∣ W - (-2)^D*(Q-2*R))
    (spectrum : W=0 ∨ W=2^D ∨ W= -(2^D)) :
    let v := (Q-2*R)%4
    (v=0 ∨ v=1 ∨ v=3) ∧
    W = (if v=0 then 0 else if v=1 then (-1)^D*2^D else -((-1)^D*2^D)) ∧
    (W≠0 ↔ Q%2=1) := by
  exact decode_normalized (normalized_sign h).2 spectrum

end CharacterSumProofs.SignRecovery
