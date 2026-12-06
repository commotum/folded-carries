import CharacterSumProofs.Bridge
import CharacterSumProofs.Coordinates
import CharacterSumProofs.Moments

namespace CharacterSumProofs
open Lean.Grind
open scoped Classical

def had {n} (x y : Bits n) : Bits n := fun i => x i && y i
def tri {n} (x y z : Bits n) := dot (had x y) z
def axis {n} (i : Fin n) : Bits n := fun j => decide (j=i)
def bitInt : Bool → Int | false => 0 | true => 1
def weight {n} (x : Bits n) : Int := coordSum (fun i => bitInt (x i))

def ones : {n : Nat} → Bits n → Nat
  | 0, _ => 0
  | n+1, x => (x 0).toNat + @ones n (fun i => x i.succ)

theorem weight_ones {n} (x : Bits n) : weight x=(ones x : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bitInt (x 0)+weight (fun i => x i.succ)=_
    rw [ones,Int.natCast_add,ih]; cases x 0 <;> rfl

theorem weight_phase {n} (x : Bits n) : phaseWeight x=C8.zeta^(ones x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change phase C8.zeta (x 0)*phaseWeight (fun i => x i.succ)=_
    rw [ones,Semiring.pow_add,ih]
    cases x 0 <;> rfl

theorem square_zero_frequency {n} (A : Rows n n) :
    raw A=sumL (cube n) (fun x => C8.zeta^(ones x+ones (act A x))) := by
  unfold raw; apply Sum.congr; intro x; rw [weight_phase,weight_phase,Semiring.pow_add]

theorem hamming_third_difference {n} (x y z : Bits n) :
    weight (bx (bx x y) z)-weight (bx x y)-weight (bx x z)-weight (bx y z)+
    weight x+weight y+weight z-weight (zeroBits n) = 4*weight (had (had x y) z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
    simp only [weight, coordSum, bx, had, zeroBits] at *
    cases x 0 <;> cases y 0 <;> cases z 0 <;> simp [bitInt] at ht ⊢ <;> omega

theorem tri_parity {n} (x y z : Bits n) : weight (had (had x y) z)%2=bitInt (tri x y z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
    have liftBit (a b : Bool) (t : Int) (h : t%2=bitInt b) :
        (bitInt a+t)%2=bitInt (a ^^ b) := by cases a <;> cases b <;> simp [bitInt] at * <;> omega
    exact liftBit ((x 0 && y 0) && z 0) _ _ ht

theorem weight_isometry_preserves_tri {n} (T : Bits n → Bits n) (lin : Bridge.Linear T)
    (pres : ∀ x, weight (T x)%8=weight x%8) (x y z : Bits n) :
    tri (T x) (T y) (T z)=tri x y z := by
  have ht := hamming_third_difference (T x) (T y) (T z)
  have hs := hamming_third_difference x y z
  rw [← lin,← lin,← lin,← lin] at ht
  have a := pres (bx (bx x y) z)
  have b := pres (bx x y)
  have c := pres (bx x z)
  have d := pres (bx y z)
  have ex := pres x; have ey := pres y; have ez := pres z
  have p := tri_parity (T x) (T y) (T z)
  have q := tri_parity x y z
  have h : bitInt (tri (T x) (T y) (T z))=bitInt (tri x y z) := by omega
  revert h; cases tri (T x) (T y) (T z) <;> cases tri x y z <;> decide

theorem dot_axis {n} (x : Bits n) (i : Fin n) : dot x (axis i)=x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [dot,axis,decide_true,Bool.and_true,Fin.succ_ne_zero,decide_false]
      rw [dot_comm]; change (x 0 ^^ dot (zeroBits n) _) = _
      simp
    · simp only [dot,axis,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero j),decide_false,
        Bool.and_false,Bool.false_xor]
      exact ih _ j

theorem hamming_weight_isometries {n} (T : Bits n → Bits n) (lin : Bridge.Linear T)
    (inj : ∀ x y, T x=T y → x=y) (onto : ∀ y, ∃ x, T x=y)
    (pres : ∀ x y z, tri (T x) (T y) (T z) = tri x y z) :
    (∀ x y, T (had x y)=had (T x) (T y)) ∧
    ∃ σ : Fin n → Fin n, (∀ i j, σ i=σ j → i=j) ∧ (∀ j, ∃ i, σ i=j) ∧
      ∀ x i, T x i=x (σ i) := by
  have idem (v : Bits n) : had v v=v := by funext i; simp [had]
  have dp (x z) : dot (T x) (T z)=dot x z := by simpa only [tri,idem] using pres x x z
  have mult (x y) : T (had x y)=had (T x) (T y) := by
    funext i; obtain ⟨z,hz⟩ := onto (axis i)
    rw [← dot_axis (T (had x y)) i, ← dot_axis (had (T x) (T y)) i, ← hz, dp]
    exact (pres x y z).symm
  have tz : T (zeroBits n)=zeroBits n := by
    have := lin (zeroBits n) (zeroBits n); simpa only [Bridge.bx_self] using this
  have nonzero (i : Fin n) : axis i ≠ zeroBits n := by
    intro h; have := congrFun h i; simp [axis,zeroBits] at this
  have pre (j : Fin n) : ∃ i, T (axis i)=axis j := by
    obtain ⟨v,hv⟩ := onto (axis j)
    have someBit : ∃ i, v i=true := by
      apply Classical.byContradiction; intro h
      have vz : v=zeroBits n := by funext i; cases hi : v i <;> simp_all [zeroBits]
      exact nonzero j (hv.symm.trans (vz ▸ tz))
    obtain ⟨i,hi⟩ := someBit
    have sub : had (axis i) v=axis i := by
      funext k; by_cases hk : k=i <;> simp [had,axis,hk,hi]
    have im := mult (axis i) v
    rw [sub,hv] at im
    have off (k : Fin n) (hk : k≠j) : T (axis i) k=false := by
      simpa [had,axis,hk] using congrFun im k
    have onbit : T (axis i) j=true := by
      cases h : T (axis i) j
      · have eqn : T (axis i)=T (zeroBits n) := by
          rw [tz]; funext k; by_cases hk : k=j
          · subst k; exact h
          · exact off k hk
        exact False.elim (nonzero i (inj _ _ eqn))
      · rfl
    exact ⟨i,funext (fun k => by
      by_cases hk : k=j
      · subst k; simpa [axis] using onbit
      · simpa [axis,hk] using off k hk)⟩
  let σ := fun j => Classical.choose (pre j)
  have maps (j) : T (axis (σ j))=axis j := Classical.choose_spec (pre j)
  have readBit (x i) : T x i=x (σ i) := by
    rw [← dot_axis (T x) i, ← maps i, dp, dot_axis]
  refine ⟨mult,σ,?_,?_,readBit⟩
  · intro i j h
    have eqn := (maps i).symm.trans ((congrArg (fun k => T (axis k)) h).trans (maps j))
    have := congrFun eqn i; simpa [axis] using this
  · intro j
    apply Classical.byContradiction; intro h
    have ht : T (axis j)=T (zeroBits n) := by
      rw [tz]; funext i; rw [readBit]; simp only [axis,zeroBits]
      exact decide_eq_false (fun hi => h ⟨i,hi⟩)
    exact nonzero j (inj _ _ ht)

private theorem binom_one (n : Nat) : C8.binom n 1=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [C8.binom]; have h : C8.binom n 0=1 := by cases n <;> rfl
                 change C8.binom n 0+C8.binom n 1=n+1
                 omega

private theorem choose_two (n : Nat) : 2*C8.binom n 2=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [C8.binom,binom_one]; cases n <;> simp_all [Nat.mul_add] <;> grind

theorem choose_three (n : Nat) : 6*C8.binom n 3=n*(n-1)*(n-2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [C8.binom]; have h := choose_two n
    cases n with
    | zero => decide
    | succ n => cases n <;> simp_all [Nat.mul_add] <;> grind

theorem cubic_counting_gap (n C : Nat) (h : n>6*C+3) : C*n^2 < C8.binom n 3 := by
  have e := choose_three n
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 6*C+4≤n by omega)
  subst n
  have h1 : 6*C+4+d-1=6*C+3+d := by omega
  have h2 : 6*C+4+d-2=6*C+2+d := by omega
  rw [h1,h2] at e
  grind

theorem cubic_fraction_bound (n C covered : Nat) (h : covered≤2^(C*n^2)) :
    covered*2^(C8.binom n 3-C*n^2) ≤ 2^(C8.binom n 3) ∨ C8.binom n 3 < C*n^2 := by
  by_cases hb : C*n^2 ≤ C8.binom n 3
  · left; have hm := Nat.mul_le_mul_right (2^(C8.binom n 3-C*n^2)) h
    rwa [← Nat.pow_add, Nat.add_sub_of_le hb] at hm
  · exact Or.inr (by omega)

/-- Beyond the indicated threshold the covered fraction is at most 2^(-choose(n,3)/2),
with the half exponent interpreted by squaring the numerator. -/
theorem cubic_exponential_shortfall (n C covered : Nat) (h : n>12*C+3)
    (params : covered≤2^(C*n^2)) : covered^2 < 2^(C8.binom n 3) := by
  have gap := cubic_counting_gap n (2*C) (by omega)
  have bound := Nat.mul_le_mul params params
  rw [← Nat.pow_add] at bound
  have e : C*n^2+C*n^2 < C8.binom n 3 := by grind
  exact Nat.lt_of_le_of_lt (by simpa [Nat.pow_succ] using bound) (Nat.pow_lt_pow_right (by decide) e)

end CharacterSumProofs
