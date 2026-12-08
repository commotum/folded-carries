import CharacterSumProofs.SignRecovery

/-! Binomial moments of 2-adic trace values, represented by compatible integer lifts. -/
namespace CharacterSumProofs.SignRecovery

open DividedPowers (factorial cancel_factorial)

/-- Representatives of a compatible system in the inverse limit of the rings ℤ/2^k. -/
structure AdicInteger where
  lift : Nat → Int
  compatible : ∀ i j, i≤j → (2:Int)^i ∣ lift j-lift i

private theorem weaken {i j : Nat} {x : Int} (le : i≤j) (h : (2:Int)^j ∣ x) : (2:Int)^i ∣ x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨2^(j-i)*z,by rw [hz,←Int.mul_assoc,←Int.pow_add,show i+(j-i)=j by omega]⟩

private theorem fall_stable {M x y : Int} (h : M ∣ x-y) (j : Nat) :
    M ∣ falling x j - falling y j := by
  induction j with
  | zero => exact Int.dvd_zero _
  | succ j ih =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := ih
    exact ⟨u*falling x j + (y-j)*v, by simp only [falling]; grind⟩

theorem choose_stable {x y : Int} (j k : Nat) (h : (2:Int)^(k+j) ∣ x-y) :
    (2:Int)^k ∣ choose x j-choose y j := by
  apply cancel_factorial j k
  rw [Int.mul_sub,choose_exact,choose_exact]
  exact fall_stable h j

private theorem powers_stable {M x y : Int} (h : M ∣ x-y) (j : Nat) : M ∣ x^j - y^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := ih
    exact ⟨u*x^j + y*v, by simp only [Int.pow_succ]; grind⟩

private theorem sum_stable {α} (xs : List α) {M : Int} {f g : α → Int}
    (h : ∀ x, M ∣ f x-g x) : M ∣ sumL xs f-sumL xs g := by
  induction xs with
  | nil => exact Int.dvd_zero _
  | cons x xs ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := h x
    exact ⟨u+v,by simp only [sumL]; grind⟩

private def sample (xs : List AdicInteger) (i : Nat) := xs.map fun x => x.lift i

/-- The j-th power moment at precision k. -/
def adicMoment (xs : List AdicInteger) (j k : Nat) := moment (sample xs k) j

/-- An integral binomial moment modulo 2^k. The extra j input bits suffice for j!. -/
def adicBinomial (xs : List AdicInteger) (j k : Nat) := binomialMoment (sample xs (k+j)) j

def adicWalsh (xs : List AdicInteger) := walsh (sample xs 1)

def AdicVanishing (xs : List AdicInteger) (D : Nat) :=
  ∀ j, 0<j → j<D → ∀ k, (2:Int)^k ∣ adicMoment xs j k

private theorem binomial_lift (xs : List AdicInteger) (j k L : Nat) (hl : k+j≤L) :
    (2:Int)^k ∣ binomialMoment (sample xs L) j - adicBinomial xs j k := by
  unfold adicBinomial binomialMoment sample
  simp only [Sum.map]
  exact sum_stable xs fun x => choose_stable j k (x.compatible _ _ hl)

private theorem power_lift (xs : List AdicInteger) (j k L : Nat) (hl : k≤L) :
    (2:Int)^k ∣ moment (sample xs L) j - adicMoment xs j k := by
  unfold adicMoment moment sample
  simp only [Sum.map]
  exact sum_stable xs fun x => powers_stable (x.compatible _ _ hl) j

private theorem walsh_lift (xs : List AdicInteger) (L : Nat) (hl : 1≤L) :
    walsh (sample xs L) = adicWalsh xs := by
  unfold adicWalsh walsh sample
  simp only [Sum.map]
  congr 1
  apply Sum.congr; intro x
  have h := Int.dvd_iff_emod_eq_zero.mp (x.compatible 1 L hl)
  simp only [Int.pow_one] at h
  unfold phase; omega

/-- Any common sufficiently precise lift gives the same finite expansion on a 2-adic input. -/
private theorem phase_lift_binomial (x : AdicInteger) (k L : Nat) (hl : 1≤L) :
    (2:Int)^k ∣ phase (x.lift 1) - truncated (x.lift L) k := by
  have h := Int.dvd_iff_emod_eq_zero.mp (x.compatible 1 L hl)
  simp only [Int.pow_one] at h
  have he : phase (x.lift 1) = phase (x.lift L) := by unfold phase; omega
  rw [he]; exact finite_binomial _ _

/-- The finite expansion uses the binomial coefficient of the 2-adic input at each order. -/
def adicTruncated (x : AdicInteger) (k : Nat) : Nat → Int
  | 0 => 0
  | j+1 => adicTruncated x k j + (-2)^j * choose (x.lift (k+j)) j

private theorem trunc_lift (x : AdicInteger) (k L j : Nat) (hl : k+j≤L) :
    (2:Int)^k ∣ truncated (x.lift L) j - adicTruncated x k j := by
  induction j with
  | zero => exact Int.dvd_zero _
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := choose_stable j k (x.compatible _ L (by omega))
    exact ⟨u+(-2)^j*v,by rw [truncated,adicTruncated]; grind⟩

theorem adic_finite_binomial (x : AdicInteger) (k : Nat) :
    (2:Int)^k ∣ phase (x.lift 1) - adicTruncated x k k := by
  obtain ⟨u,hu⟩ := phase_lift_binomial x k (2*k+1) (by omega)
  obtain ⟨v,hv⟩ := trunc_lift x k (2*k+1) k (by omega)
  exact ⟨u+v,by grind⟩

/-- The binomial moment itself forms a compatible system of 2-adic digits. -/
def binomialInteger (xs : List AdicInteger) (j : Nat) : AdicInteger where
  lift := adicBinomial xs j
  compatible i k h := binomial_lift xs j i (k+j) (by omega)

private theorem low_mod {xs D} (van : AdicVanishing xs D) (L : Nat) :
    VanishingMod (sample xs L) D ((2:Int)^L) := fun j h l => van j h l L

private theorem lower_pair {xs D} (van : AdicVanishing xs D) (j L : Nat) (pos : 0<j) (le : j≤D) :
    (2:Int)^L ∣ pairs j * moment (sample xs L) (j-1) := by
  by_cases h : j=1
  · subst j; simp [pairs]
  · exact Int.dvd_mul_of_dvd_right (van _ (by omega) (by omega) L)

private theorem leading_approx {xs D} (van : AdicVanishing xs D) (j L : Nat)
    (pos : 0<j) (le : j≤D) :
    (2:Int)^L ∣ (factorial j:Int)*binomialMoment (sample xs L) j - moment (sample xs L) j := by
  obtain ⟨u,hu⟩ := moment_expansion_mod (low_mod van L) j (by omega)
  obtain ⟨v,hv⟩ := lower_pair van j L pos le
  exact ⟨u-v,by grind⟩

private theorem low_binomial {xs D} (van : AdicVanishing xs D) (j k L : Nat)
    (pos : 0<j) (lt : j<D) (hl : k+j≤L) : (2:Int)^k ∣ binomialMoment (sample xs L) j := by
  apply cancel_factorial j k
  apply weaken hl
  obtain ⟨u,hu⟩ := leading_approx van j L pos (by omega)
  obtain ⟨v,hv⟩ := van j pos lt L
  exact ⟨u+v,by unfold adicMoment at hv; grind⟩

/-- Q and R are the two integral divided-moment quotients, at every residue precision. -/
theorem adic_top_moments {xs D} (van : AdicVanishing xs D) (pos : 0<D) (k : Nat) :
    ((2:Int)^k ∣ (factorial D:Int)*adicBinomial xs D k - adicMoment xs D k) ∧
    ((2:Int)^k ∣ (factorial (D+1):Int)*adicBinomial xs (D+1) k -
      (adicMoment xs (D+1) k-pairs (D+1)*adicMoment xs D k)) := by
  constructor
  · obtain ⟨u,hu⟩ := weaken (show k≤k+D by omega) (leading_approx van D (k+D) pos (by omega))
    obtain ⟨v,hv⟩ := power_lift xs D k (k+D) (by omega)
    exact ⟨u+v,by unfold adicBinomial; grind⟩
  · let L := k+(D+1)
    obtain ⟨u,hu⟩ := weaken (show k≤L by dsimp [L]; omega)
      (moment_expansion_mod (low_mod van L) (D+1) (by omega))
    rw [Nat.add_sub_cancel] at hu
    obtain ⟨v,hv⟩ := power_lift xs (D+1) k L (by dsimp [L]; omega)
    obtain ⟨w,hw⟩ := power_lift xs D k L (by dsimp [L]; omega)
    exact ⟨u+v-pairs (D+1)*w,by change _ * binomialMoment (sample xs L) _ - _ = _; grind⟩

private theorem truncated_low_adic {xs D} (van : AdicVanishing xs D) (s k L : Nat)
    (bound : s+1≤D) (hl : k+D≤L) :
    (2:Int)^k ∣ sumL (sample xs L) (fun x => truncated x (s+1)) - (xs.length:Int) := by
  induction s with
  | zero =>
    have h (x : Int) : truncated x 1=1 := rfl
    simp only [h,Sum.const,Int.mul_one]
    change _ ∣ (↑(sample xs L).length:Int) - ↑xs.length
    simp [sample]
  | succ s ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := low_binomial van (s+1) k L (by omega) (by omega) (by omega)
    have step (x : Int) : truncated x (s+1+1) = truncated x (s+1) + (-2)^(s+1)*choose x (s+1) := rfl
    simp only [step,Sum.add,Sum.mul]
    change (2:Int)^k ∣ (sumL _ (fun x => truncated x (s+1)) +
      (-2)^(s+1)*binomialMoment _ (s+1)) - _
    exact ⟨u+(-2)^(s+1)*v,by grind⟩

/-- The restored Walsh sum for arbitrary 2-adic traces obeys the two-term congruence. -/
theorem adic_walsh_truncation {xs n D} (van : AdicVanishing xs D) (pos : 0<D)
    (width : D+2≤n) (card : xs.length+1=2^n) :
    let k := D+2
    (2:Int)^k ∣ adicWalsh xs -
      (-2)^D*(adicBinomial xs D k - 2*adicBinomial xs (D+1) k) := by
  intro k
  let L := k+(D+1)
  have hl : 1≤L := by dsimp [L,k]; omega
  have fa : (2:Int)^k ∣ sumL (sample xs L) phase -
      sumL (sample xs L) (fun x => truncated x k) :=
    sum_stable _ (fun x => finite_binomial x k)
  obtain ⟨u,hu⟩ := fa
  have tr : sumL (sample xs L) (fun x => truncated x k) =
      sumL (sample xs L) (fun x => truncated x D) +
      (-2)^D*binomialMoment (sample xs L) D +
      (-2)^(D+1)*binomialMoment (sample xs L) (D+1) := by
    dsimp only [k]
    simp only [truncated,Sum.add,Sum.mul,binomialMoment]
  rw [tr,Int.pow_succ (n:=D)] at hu
  obtain ⟨v,hv⟩ := truncated_low_adic van (D-1) k L (by omega) (by dsimp [L]; omega)
  rw [show D-1+1=D by omega] at hv
  obtain ⟨b,hb⟩ := binomial_lift xs D k L (by dsimp [L]; omega)
  obtain ⟨c,hc⟩ := binomial_lift xs (D+1) k L (by dsimp [L]; omega)
  have len : (xs.length:Int)+1 = (2:Int)^n := by exact_mod_cast card
  have he : (2:Int)^n=2^k*2^(n-k) := by rw [←Int.pow_add]; congr 1; dsimp [k]; omega
  rw [←walsh_lift xs L hl]
  exact ⟨u+v+(-2)^D*(b-2*c)+2^(n-k),by unfold walsh; grind⟩

/-- Twice the next divided moment, written with its integral numerator and denominator. -/
def TwiceNext (xs : List AdicInteger) (D : Nat) (t : AdicInteger) :=
  ∀ k, (2:Int)^k ∣ (factorial (D+1):Int)*t.lift k - 2*adicMoment xs (D+1) k

/-- At every precision, 2R+DQ is the integral quotient 2 M_(D+1)/(D+1)!. -/
def twiceNextInteger (xs : List AdicInteger) (D : Nat) : AdicInteger where
  lift k := 2*adicBinomial xs (D+1) k + D*adicBinomial xs D k
  compatible i j le := by
    obtain ⟨u,hu⟩ := (binomialInteger xs (D+1)).compatible i j le
    obtain ⟨v,hv⟩ := (binomialInteger xs D).compatible i j le
    exact ⟨2*u+D*v, by simp only [binomialInteger] at hu hv; grind⟩

theorem twiceNext_exact {xs D} (van : AdicVanishing xs D) (pos : 0<D) :
    TwiceNext xs D (twiceNextInteger xs D) := by
  intro k
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := adic_top_moments van pos k
  have hp := pairs_double D
  have hf : (factorial (D+1):Int) = (D+1:Int)*(factorial D:Int) := by
    simp [factorial,Int.natCast_mul]
  simp only [twiceNextInteger,hf] at hv ⊢
  exact ⟨(D+1:Int)*D*u + 2*v,by grind⟩

private theorem twiceNext_unique {xs D} {t t' : AdicInteger}
    (h : TwiceNext xs D t) (h' : TwiceNext xs D t') (k : Nat) :
    (2:Int)^k ∣ t.lift k - t'.lift k := by
  let L := k+(D+1)
  obtain ⟨u,hu⟩ := h L
  obtain ⟨v,hv⟩ := h' L
  have diff : (2:Int)^k ∣ t.lift L - t'.lift L :=
    cancel_factorial (D+1) k ⟨u-v,by change _ = 2^L*(u-v); grind⟩
  obtain ⟨w,hw⟩ := diff
  obtain ⟨b,hb⟩ := t.compatible k L (by dsimp [L]; omega)
  obtain ⟨c,hc⟩ := t'.compatible k L (by dsimp [L]; omega)
  exact ⟨w-b+c,by grind⟩

/-- Recovery directly from 2-adic traces, the mod-eight representatives, and the degree floor. -/
theorem adic_register_recovery {xs n D} (van : AdicVanishing xs D) (pos : 0<D)
    (width : D+2≤n) (card : xs.length+1=2^n)
    (T : AdicInteger) (ht : TwiceNext xs D T) (q t : Int)
    (hq : q%8=(adicBinomial xs D 3)%8) (ht8 : t%8=(T.lift 3)%8) :
    let r := ((t-D*q)%8)/2
    q%4 = (adicBinomial xs D 3)%4 ∧ r%2 = (adicBinomial xs (D+1) 3)%2 ∧
    (adicWalsh xs / 2^D)%4 = ((-1)^D*(q-2*r))%4 := by
  intro r
  let k := D+2
  have hk : 3≤k := by dsimp [k]; omega
  obtain ⟨u,hu⟩ := twiceNext_unique ht (twiceNext_exact van pos) 3
  change T.lift 3 - (2*adicBinomial xs (D+1) 3+D*adicBinomial xs D 3) = 8*u at hu
  have reg := register_recovery (D:=D) hq
    (show t%8=(2*adicBinomial xs (D+1) 3+D*adicBinomial xs D 3)%8 by omega)
  obtain ⟨v,hv⟩ := (binomialInteger xs D).compatible 3 k hk
  obtain ⟨w,hw⟩ := (binomialInteger xs (D+1)).compatible 3 k hk
  change adicBinomial xs D k-adicBinomial xs D 3=8*v at hv
  change adicBinomial xs (D+1) k-adicBinomial xs (D+1) 3=8*w at hw
  have hs := (normalized_sign (adic_walsh_truncation van pos width card)).2
  change _ = ((-1)^D*(adicBinomial xs D k-2*adicBinomial xs (D+1) k))%4 at hs
  refine ⟨reg.1,reg.2.2,?_⟩
  rw [hs,Int.mul_emod,Int.mul_emod ((-1)^D) (q-2*r)]
  have he : (adicBinomial xs D k-2*adicBinomial xs (D+1) k)%4 = (q-2*r)%4 := by
    dsimp only [r]; omega
  rw [he]

/-- End-to-end decoding of the exact three-valued Walsh coefficient and its support bit. -/
theorem adic_spectrum_recovery {xs n D} (van : AdicVanishing xs D) (pos : 0<D)
    (width : D+2≤n) (card : xs.length+1=2^n)
    (T : AdicInteger) (ht : TwiceNext xs D T) (q t : Int)
    (hq : q%8=(adicBinomial xs D 3)%8) (ht8 : t%8=(T.lift 3)%8)
    (spectrum : adicWalsh xs=0 ∨ adicWalsh xs=2^D ∨ adicWalsh xs= -(2^D)) :
    let r := ((t-D*q)%8)/2
    let v := (q-2*r)%4
    (v=0 ∨ v=1 ∨ v=3) ∧
    adicWalsh xs = (if v=0 then 0 else if v=1 then (-1)^D*2^D else -((-1)^D*2^D)) ∧
    (adicWalsh xs≠0 ↔ q%2=1) := by
  exact decode_normalized (adic_register_recovery van pos width card T ht q t hq ht8).2.2 spectrum

end CharacterSumProofs.SignRecovery
