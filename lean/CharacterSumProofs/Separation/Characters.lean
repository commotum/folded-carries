import CharacterSumProofs.Finite

namespace CharacterSumProofs.Separation
open Lean.Grind
open scoped Classical

def binarySign (b : Bool) : Int := if b then -1 else 1

theorem binarySign_xor (a b : Bool) :
    binarySign (a ^^ b) = binarySign a * binarySign b := by cases a <;> cases b <;> decide

theorem sign_orthogonal {k} (u v : Bits k) :
    sumL (cube k) (fun l => binarySign (dot u l)*binarySign (dot v l)) =
      if u=v then (2:Int)^k else 0 := by
  have scalar (b : Bool) : C8.scalar (binarySign b) = sign b := by cases b <;> decide
  have sum (xs : List (Bits k)) (f : Bits k → Int) :
      C8.scalar (sumL xs f) = sumL xs (fun x => C8.scalar (f x)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [sumL,← ih]; exact Ring.intCast_add _ _
  have mult (a b : Int) : C8.scalar (a*b) = C8.scalar a*C8.scalar b := Ring.intCast_mul _ _
  have h := orthogonal u v
  simp only [← scalar,← mult,← sum] at h
  split <;> rename_i cond
  · have p : (2:C8)^k=C8.scalar ((2:Int)^k) := (Ring.intCast_pow (α := C8) 2 k).symm
    rw [if_pos cond,p] at h
    exact congrArg C8.a h
  · rw [if_neg cond] at h; exact congrArg C8.a h

end CharacterSumProofs.Separation
