import CharacterSumProofs.Separation.ExtentCore

namespace CharacterSumProofs.Separation
open Lean.Grind

/-- Little-endian positional evaluation, with signed digits. -/
def radixSum (B : Int) : {b : Nat} → (Fin b → Int) → Int
  | 0, _ => 0
  | b+1, E => E 0 + B * @radixSum B b (fun i => E i.succ)

def carryFromEnd (B : Int) : {b : Nat} → (Fin b → Int) → Int → Fin (b+1) → Int
  | 0, _, last => fun _ => last
  | b+1, E, last =>
    let tail := @carryFromEnd B b (fun i => E i.succ) last
    Fin.cases (B*tail 0 - E 0) tail

def RadixSteps {b} (B : Int) (E : Fin b → Int) (c : Fin (b+1) → Int) :=
  ∀ i, E i + c i.castSucc = B*c i.succ

theorem carry_from_end_spec {b} (B : Int) (E : Fin b → Int) (last : Int) :
    let c := carryFromEnd B E last
    c (Fin.last b) = last ∧ RadixSteps B E c ∧ c 0 + radixSum B E = B^b*last := by
  induction b with
  | zero => exact ⟨rfl, fun i => i.elim0, by simp [carryFromEnd,radixSum]⟩
  | succ b ih =>
    obtain ⟨hl,hs,he⟩ := ih (fun i => E i.succ)
    refine ⟨hl, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j => hs j) i
      change E 0 + (B*carryFromEnd B (fun i : Fin b => E i.succ) last 0 - E 0) =
        B*carryFromEnd B (fun i : Fin b => E i.succ) last 0
      omega
    · change B*_ - E 0 + (E 0 + B*_) = B^(b+1)*last
      have := congrArg (B*·) he
      rw [Int.pow_succ]; grind

theorem carry_determined_by_end {b} {B : Int} {E : Fin b → Int} {c : Fin (b+1) → Int}
    (s : RadixSteps B E c) : c = carryFromEnd B E (c (Fin.last b)) := by
  induction b with
  | zero => funext i; exact congrArg c (Fin.ext (by simp))
  | succ b ih =>
    have ht := ih (E := fun i => E i.succ) (c := fun i => c i.succ) (fun i => s i.succ)
    funext i; refine Fin.cases ?_ (fun j => congrFun ht j) i
    have e := congrFun ht 0
    have h := s 0
    change c 0 = B*_ - E 0
    change E 0 + c 0 = B*c (0 : Fin (b+1)).succ at h
    change c (0 : Fin (b+1)).succ = carryFromEnd B _ (c (Fin.last (b+1))) 0 at e
    rw [← e]; grind

def Folded {b} (B T : Int) (E : Fin b → Int) (c : Fin (b+1) → Int) :=
  c (Fin.last b) = T*c 0 ∧ RadixSteps B E c

theorem generalized_folded_carry_iff {b h : Nat} (δ : Nat) (hb : 0 < b) (hh : 0 < h)
    (E : Fin b → Int) : ((2:Int)^(b*h+δ)-1) ∣ radixSum (2^h) E ↔
    ∃ c, Folded (2^h) (2^δ) E c ∧ ∀ d, Folded (2^h) (2^δ) E d → d=c := by
  let B : Int := 2^h
  let T : Int := 2^δ
  let m : Int := 2^(b*h+δ)-1
  have hm : m = B^b*T-1 := by simp only [m,B,T,Int.pow_add,Nat.mul_comm b h,Int.pow_mul]
  have nz : m ≠ 0 := by
    have pos := Nat.mul_pos hb hh
    obtain ⟨k,hk⟩ : ∃ k, b*h+δ=k+1 := ⟨b*h+δ-1, by omega⟩
    have hp := Int.pow_pos (m := k) (by decide : (0:Int)<2)
    dsimp [m]; rw [hk,Int.pow_succ]; omega
  have origin {d} (s : Folded B T E d) : radixSum B E = m*d 0 := by
    have e := (carry_from_end_spec B E (d (Fin.last b))).2.2
    rw [← carry_determined_by_end s.2, s.1] at e
    rw [hm]; grind
  constructor
  · rintro ⟨a,ha⟩
    let c := carryFromEnd B E (T*a)
    obtain ⟨hl,hs,he⟩ := carry_from_end_spec B E (T*a)
    change radixSum B E = m*a at ha
    have hc : c 0=a := by dsimp only [c]; rw [hm] at ha; grind
    have good : Folded B T E c := ⟨by rw [hc]; exact hl, hs⟩
    refine ⟨c,good,fun d hd => ?_⟩
    have same := Int.eq_of_mul_eq_mul_left nz ((origin hd).symm.trans ha)
    rw [carry_determined_by_end hd.2,hd.1,same]
  · rintro ⟨d,hd,_⟩; exact ⟨d 0, origin hd⟩

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

def coherent {J : Type} (js : List J) (b A : J → R × R) :=
  (sumL js (fun j => (cmul (b j) (A j)).1), sumL js (fun j => (cmul (b j) (A j)).2))

theorem marked_perturbation_envelope {J : Type} (js : List J) (b A : J → R × R) :
    normSq (coherent js b A) ≤
      OfNat.ofNat js.length * sumL js (fun j => normSq (b j)*normSq (A j)) := by
  let z := fun j => cmul (b j) (A j)
  have re := dot_cauchy js (fun _ => 1) (fun j => (z j).1)
  have im := dot_cauchy js (fun _ => 1) (fun j => (z j).2)
  simp only [Semiring.one_mul, Sum.const, Semiring.mul_one] at re im
  have pair : (fun j => normSq (b j)*normSq (A j)) =
      fun j => (z j).1*(z j).1 + (z j).2*(z j).2 := by
    funext j; simp only [normSq,z,cmul]; grind
  rw [pair,Sum.add]
  change _ + _ ≤ _
  dsimp only [coherent]
  dsimp only [z] at *
  grind

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem marked_proposal_normalized {J Y : Type} (js : List J) (ys : List Y)
    (b : J → R × R) (A : J → Y → R × R) (weights : sumL js (fun j => normSq (b j)) = 1)
    (branches : ∀ j, sumL ys (fun y => normSq (A j y)) = 1) :
    sumL ys (fun y => sumL js (fun j => normSq (b j)*normSq (A j y))) = 1 := by
  rw [Sum.swap]; simpa only [Sum.mul, branches, Semiring.mul_one] using weights

/-- The combined circuit acts isometrically. The envelope test accepts joint
mass invM times its Born law, including outputs of zero proposal mass. -/
theorem marked_acceptance_mass {J Y : Type} (js : List J) (ys : List Y) (b : J → R × R)
    (A : J → Y → R × R) (input : Y → R × R) (U : (Y → R × R) → Y → R × R)
    (acts : ∀ y, coherent js b (fun j => A j y) = U input y)
    (unitary : ∀ v, sumL ys (fun y => normSq (U v y)) = sumL ys (fun y => normSq (v y)))
    (unit : sumL ys (fun y => normSq (input y)) = 1) (invM : R)
    (inverse : OfNat.ofNat js.length * invM = 1) :
    sumL ys (fun y => invM*normSq (coherent js b (fun j => A j y))) = invM ∧
      OfNat.ofNat js.length * invM = 1 := by
  rw [Sum.mul]; simp only [acts,unitary,unit,Semiring.mul_one]; exact ⟨True.intro,inverse⟩


section Rejection
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K]
open scoped Classical

noncomputable def acceptCoin (invM p q : K) := if q=0 then 0 else (invM*p)/q

theorem rejection_accepted_mass {Y : Type} (ys : List Y) (P Q : Y → K) (M invM : K)
    (inv : M*invM=1) (nn : 0 ≤ invM)
    (pnn : ∀ y, 0 ≤ P y) (qnn : ∀ y, 0 ≤ Q y)
    (envelope : ∀ y, P y ≤ M*Q y) (unit : sumL ys P=1) :
    (∀ y, 0 ≤ acceptCoin invM (P y) (Q y) ∧ acceptCoin invM (P y) (Q y) ≤ 1 ∧
      Q y*acceptCoin invM (P y) (Q y)=invM*P y) ∧
    sumL ys (fun y => Q y*acceptCoin invM (P y) (Q y))=invM := by
  have law (y : Y) : 0 ≤ acceptCoin invM (P y) (Q y) ∧ acceptCoin invM (P y) (Q y) ≤ 1 ∧
      Q y*acceptCoin invM (P y) (Q y)=invM*P y := by
    have hp := pnn y; have hq := qnn y; have he := envelope y
    by_cases z : Q y=0
    · rw [acceptCoin,if_pos z,z]; rw [z,Semiring.mul_zero] at he
      have eq : P y=0 := by grind
      rw [eq]; grind
    · let a := acceptCoin invM (P y) (Q y)
      have pay : a*Q y=invM*P y := by
        dsimp only [a]; rw [acceptCoin,if_neg z]; exact Field.div_mul_cancel z
      have hq' : 0 < Q y := by grind
      have low : 0 ≤ a := by
        apply Classical.byContradiction; intro e
        have t := OrderedRing.mul_lt_mul_of_pos_right (show a<0 by grind) hq'
        have := OrderedRing.mul_nonneg nn hp; grind
      have high : a ≤ 1 := by
        apply Classical.byContradiction; intro e
        have t := OrderedRing.mul_lt_mul_of_pos_right (show 1<a by grind) hq'
        have b := OrderedRing.mul_le_mul_of_nonneg_left he nn
        have h := congrArg (· * Q y) inv; grind
      exact ⟨low,high,by change Q y*a=_; grind⟩
  refine ⟨law,?_⟩
  rw [Sum.congr _ (fun y => (law y).2.2),Sum.mul,unit,Semiring.mul_one]

/-- The complete rejection law for a coherent unitary circuit. All branch
probabilities and the proposal and accepted masses are computed from amplitudes. -/
theorem marked_rejection_law {J Y : Type} (js : List J) (ys : List Y) (b : J → K × K)
    (A : J → Y → K × K) (weights : sumL js (fun j => normSq (b j))=1)
    (branches : ∀ j, sumL ys (fun y => normSq (A j y))=1)
    (input : Y → K × K) (U : (Y → K × K) → Y → K × K)
    (unit : sumL ys (fun y => normSq (input y))=1)
    (isometry : ∀ v, sumL ys (fun y => normSq (U v y))=sumL ys (fun y => normSq (v y)))
    (acts : ∀ y, coherent js b (fun j => A j y)=U input y)
    (invM : K) (inv : OfNat.ofNat js.length*invM=1) (nn : 0 ≤ invM) :
    let P := fun y => normSq (coherent js b (fun j => A j y))
    let Q := fun y => sumL js (fun j => normSq (b j)*normSq (A j y))
    sumL ys Q=1 ∧
    (∀ y, 0 ≤ acceptCoin invM (P y) (Q y) ∧ acceptCoin invM (P y) (Q y) ≤ 1 ∧
      Q y*acceptCoin invM (P y) (Q y)=invM*P y) ∧
    sumL ys (fun y => Q y*acceptCoin invM (P y) (Q y))=invM := by
  intro P Q
  refine ⟨marked_proposal_normalized js ys b A weights branches,?_⟩
  apply rejection_accepted_mass ys P Q _ invM inv nn (fun _ => normSq_nonneg _)
    (fun y => sum_nonneg js _ (fun j _ => OrderedRing.mul_nonneg (normSq_nonneg _) (normSq_nonneg _)))
    (fun y => marked_perturbation_envelope js b (fun j => A j y))
  dsimp only [P]; simp only [acts,isometry,unit]

end Rejection
end CharacterSumProofs.Separation
