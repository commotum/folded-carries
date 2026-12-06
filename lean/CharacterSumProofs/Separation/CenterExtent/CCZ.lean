import CharacterSumProofs.Separation.ExtentCore

namespace CharacterSumProofs.Separation
open Lean.Grind

def ccz (x : Bits 3) := x 0 && x 1 && x 2

private def negSign (b : Bool) : Int := if b then -1 else 1

def truthParity {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | x::xs => f x ^^ truthParity f xs

private theorem parity_xor {α : Type} (xs : List α) (f g : α → Bool) :
    truthParity (fun x => f x ^^ g x) xs = (truthParity f xs ^^ truthParity g xs) := by
  induction xs <;> simp only [truthParity, *, Bool.xor_assoc,Bool.xor_left_comm] <;> rfl

private theorem sign_sum_mod_four {α : Type} (xs : List α) (f : α → Bool) :
    (sumL xs (fun x => negSign (f x)) - (xs.length : Int)) % 4 =
    if truthParity f xs then 2 else 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumL,List.length_cons,Int.natCast_succ,truthParity]
    have step (b p : Bool) (S L : Int) (e : (S-L)%4 = if p then 2 else 0) :
        (negSign b + S - (L+1)) % 4 = if b ^^ p then 2 else 0 := by
      cases b <;> cases p <;> simp [negSign] at * <;> omega
    exact step _ _ _ _ ih


def threeBits (a b c : Bool) : Bits 3 := cons a (cons b (cons c Fin.elim0))

def quadraticThree (c u v w uv uw vw : Bool) (x : Bits 3) :=
  c ^^ (u && x 0) ^^ (v && x 1) ^^ (w && x 2) ^^ (uv && x 0 && x 1) ^^
    (uw && x 0 && x 2) ^^ (vw && x 1 && x 2)

theorem three_bit_clifford_iff (f : Bits 3 → Bool) : truthParity f (cube 3)=false ↔
    ∃ c u v w uv uw vw, f=quadraticThree c u v w uv uw vw := by
  let f₀ := f (threeBits false false false)
  let a := f (threeBits true false false)
  let b := f (threeBits false true false)
  let c := f (threeBits false false true)
  let d := f (threeBits true true false)
  let e := f (threeBits true false true)
  let g := f (threeBits false true true)
  let h := f (threeBits true true true)
  constructor
  · intro parity
    refine ⟨f₀,a ^^ f₀,b ^^ f₀,c ^^ f₀,d ^^ a ^^ b ^^ f₀,e ^^ a ^^ c ^^ f₀,g ^^ b ^^ c ^^ f₀,?_⟩
    change (f₀ ^^ (c ^^ (b ^^ (g ^^ (a ^^ (e ^^ (d ^^ (h ^^ false))))))))=false at parity
    have table : ∀ x y z : Bool,
        f (threeBits x y z) = quadraticThree f₀ (a ^^ f₀) (b ^^ f₀) (c ^^ f₀)
          (d ^^ a ^^ b ^^ f₀) (e ^^ a ^^ c ^^ f₀) (g ^^ b ^^ c ^^ f₀) (threeBits x y z) := by
      intro x y z; cases x <;> cases y <;> cases z
      all_goals simp only [quadraticThree,threeBits,cons_zero,show (1:Fin 3)=(0:Fin 2).succ from rfl,
        show (2:Fin 3)=(0:Fin 1).succ.succ from rfl,cons_succ,Bool.and_true,Bool.and_false,
        Bool.xor_false]
      all_goals first | change f₀=_ | change c=_ | change b=_ | change g=_ | change a=_ | change e=_ | change d=_ | change h=_
      all_goals revert parity
      all_goals generalize f₀=z₀; generalize a=z₁; generalize b=z₂; generalize c=z₃
      all_goals generalize d=z₄; generalize e=z₅; generalize g=z₆; generalize h=z₇
      all_goals revert z₀ z₁ z₂ z₃ z₄ z₅ z₆ z₇; decide
    funext x
    have η : threeBits (x 0) (x 1) (x 2)=x := by
      funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun t => t.elim0) k) j) i
    exact η ▸ table (x 0) (x 1) (x 2)
  · rintro ⟨c₀,c₁,c₂,c₃,c₄,c₅,c₆,rfl⟩
    revert c₀ c₁ c₂ c₃ c₄ c₅ c₆
    decide

/-- On three bits the cubic coefficient of the algebraic normal form is
the parity of the truth table. A full-support real Clifford has coefficient zero. -/
theorem ccz_quadratic_overlap (q : Bits 3 → Bool) (quadratic : truthParity q (cube 3)=false) :
    let s := sumL (cube 3) (fun x => negSign (ccz x ^^ q x)); -6 ≤ s ∧ s ≤ 6 := by
  intro s
  have p : truthParity ccz (cube 3) = true := by decide
  have mod4 := sign_sum_mod_four (cube 3) (fun x => ccz x ^^ q x)
  rw [parity_xor,p,quadratic,cube_length] at mod4
  let f := fun x => negSign (ccz x ^^ q x)
  have lo := sum_mono (cube 3) (fun _ => (-1:Int)) f (fun x _ => by dsimp [f,negSign]; split <;> decide)
  have hi := sum_mono (cube 3) f (fun _ => (1:Int)) (fun x _ => by dsimp [f,negSign]; split <;> decide)
  rw [Sum.const,cube_length] at lo hi
  change 8*(-1) ≤ sumL (cube 3) f at lo
  change sumL (cube 3) f ≤ 8*1 at hi
  change -6 ≤ sumL (cube 3) f ∧ sumL (cube 3) f ≤ 6
  change (sumL (cube 3) f-8)%4=2 at mod4
  omega

theorem ccz_full_stabilizer_bound (q l : Bits 3 → Bool)
    (hq : truthParity q (cube 3)=false) (hl : truthParity l (cube 3)=false) :
    let f := fun x => negSign (ccz x ^^ q x)
    let u := sumL (cube 3) (fun x => if l x then 0 else f x)
    let v := sumL (cube 3) (fun x => if l x then f x else 0)
    16*(u*u+v*v) ≤ 9*8*8 := by
  intro f u v
  have plus : u+v=sumL (cube 3) f := by
    dsimp only [u,v]; rw [← Sum.add]; apply Sum.congr; intro x; cases l x <;> simp
  have minus : u-v=sumL (cube 3) (fun x => negSign (ccz x ^^ (q x ^^ l x))) := by
    change u + -v = _
    rw [show -v = (-1)*v by grind]
    dsimp only [u,v]; rw [← Sum.mul,← Sum.add]
    apply Sum.congr; intro x; dsimp [f]; cases l x <;> cases q x <;> cases ccz x <;> decide
  have a := ccz_quadratic_overlap q hq
  have b := ccz_quadratic_overlap (fun x => q x ^^ l x) (by rw [parity_xor,hq,hl]; rfl)
  change -6 ≤ sumL (cube 3) f ∧ _ at a
  rw [← plus] at a
  change -6 ≤ _ ∧ _ ≤ 6 at b
  rw [← minus] at b
  have hp := Int.mul_nonneg (show 0 ≤ 6-(u+v) by omega) (show 0 ≤ 6+(u+v) by omega)
  have hm := Int.mul_nonneg (show 0 ≤ 6-(u-v) by omega) (show 0 ≤ 6+(u-v) by omega)
  grind

/-- A proper affine support contains at most four of the eight words. -/
theorem ccz_proper_stabilizer_bound {α : Type} (support : List α) (size : support.length ≤ 4)
    (u v : α → Int) (unit : ∀ x, u x*u x+v x*v x=1) :
    let a := sumL support u; let b := sumL support v
    16*(a*a+b*b) ≤ 9*8*(support.length : Int) := by
  intro a b
  have first := dot_cauchy support (fun _ => (1:Int)) u
  have second := dot_cauchy support (fun _ => (1:Int)) v
  simp only [Int.one_mul,Sum.const,Int.mul_one] at first second
  have n := Sum.add support (fun x => u x*u x) (fun x => v x*v x)
  simp only [unit,Sum.const,Int.mul_one] at n
  change (support.length : Int) = _ at n
  have scale := congrArg ((support.length : Int)*·) n
  change sumL support u * sumL support u ≤ (support.length : Int)*_ at first
  change sumL support v * sumL support v ≤ (support.length : Int)*_ at second
  have cap := Int.mul_le_mul_of_nonneg_right (show (support.length : Int) ≤ 4 by omega)
    (Int.natCast_nonneg support.length)
  dsimp only [a,b]; grind

/-- The eight translated CCZ derivatives are real quadratic stabilizers.
Their equal coefficients are 1/6, whose squared one-norm is 16/9. -/
theorem ccz_extent_attainment :
    (∀ a : Bits 3, truthParity (fun x => ccz x ^^ ccz (bx a x)) (cube 3)=false) ∧
    (∀ x : Bits 3, sumL (cube 3) (fun a => negSign (ccz x ^^ ccz (bx a x))) =
      6*negSign (ccz x)) ∧ 9*(8:Int)^2=16*6^2 := by
  have invariance (f : Bits 3 → Bool) (a : Bits 3) :
      truthParity (fun x => f (bx a x)) (cube 3) = truthParity f (cube 3) := by
    have h : ∀ {n} (f : Bits n → Bool) (a : Bits n),
        truthParity (fun x => f (bx a x)) (cube n) = truthParity f (cube n) := by
      intro n f a
      have r := cube_shift_sum a (fun x => negSign (f x))
      have c (x : Bits n) : bx a x=bx x a := funext fun i => Bool.xor_comm ..
      have b := sign_sum_mod_four (cube n) (fun x => f (bx a x))
      simp only [c] at b ⊢
      rw [r] at b
      have t := sign_sum_mod_four (cube n) f
      have eq := b.symm.trans t
      generalize truthParity f (cube n)=u at eq ⊢
      generalize truthParity (fun x => f (bx x a)) (cube n)=v at eq ⊢
      cases u <;> cases v <;> simp_all
    exact h f a
  refine ⟨fun a => ?_,fun x => ?_,by decide⟩
  · rw [parity_xor,invariance,Bool.xor_self]
  · have mul (a b : Bool) : negSign (a ^^ b)=negSign a*negSign b := by cases a <;> cases b <;> decide
    simp only [mul,Sum.mul,cube_shift_sum x (fun y => negSign (ccz y))]
    rw [show sumL (cube 3) (fun y => negSign (ccz y))=6 by decide]; grind

/-- The overlap with +++ is the mean of the eight CCZ signs. -/
theorem ccz_plus_attainment :
    let t := sumL (cube 3) (fun x => if x 0 && x 1 && x 2 then (-1:Int) else 1)
    16*t*t = 9*8*8 := by decide

end CharacterSumProofs.Separation
