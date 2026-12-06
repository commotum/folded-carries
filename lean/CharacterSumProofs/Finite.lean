import CharacterSumProofs.Cyclotomic

namespace CharacterSumProofs
open Lean.Grind
open scoped Classical

abbrev Bits (n : Nat) := Fin n → Bool
abbrev Rows (t w : Nat) := Fin t → Bits w
def cons {α : Type} {n : Nat} (b : α) (x : Fin n → α) : Fin (n+1) → α := Fin.cases b x
@[simp] theorem cons_zero {α} {n} (b : α) (x : Fin n → α) : cons b x 0 = b := rfl
@[simp] theorem cons_succ {α} {n} (b : α) (x : Fin n → α) (i) : cons b x i.succ = x i := rfl
@[simp] theorem cons_eta {α} {n} (x : Fin (n+1) → α) : cons (x 0) (fun i => x i.succ) = x := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i
@[simp] theorem cons_eq {α} {n} {a b : α} {x y : Fin n → α} :
    cons a x = cons b y ↔ a=b ∧ x=y := by
  constructor
  · intro h; exact ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩
  · rintro ⟨rfl,rfl⟩; rfl

def cube : (n : Nat) → List (Bits n)
  | 0 => [Fin.elim0]
  | n+1 => (cube n).map (cons false) ++ (cube n).map (cons true)

def sumL {α R : Type} [CommRing R] : List α → (α → R) → R
  | [], _ => 0
  | a::xs, f => f a + sumL xs f

namespace Sum
variable {α β R : Type} [CommRing R]
theorem congr (xs : List α) {f g : α → R} (h : ∀ a, f a = g a) : sumL xs f = sumL xs g :=
  congrArg (sumL xs) (funext h)

theorem add (xs : List α) (f g : α → R) :
    sumL xs (fun a => f a + g a) = sumL xs f + sumL xs g := by
  induction xs with
  | nil => simp only [sumL]; grind
  | cons a xs ih => simp only [sumL, ih]; grind

theorem mul (xs : List α) (c : R) (f : α → R) :
    sumL xs (fun a => c * f a) = c * sumL xs f := by
  induction xs with
  | nil => simp only [sumL]; grind
  | cons a xs ih => simp only [sumL, ih]; grind

theorem const (xs : List α) (c : R) : sumL xs (fun _ => c) = OfNat.ofNat xs.length * c := by
  induction xs with
  | nil => simp only [sumL, List.length_nil]; grind
  | cons a xs ih => rw [sumL, List.length_cons, Semiring.ofNat_succ, ih]; grind

theorem swap (xs : List α) (ys : List β) (f : α → β → R) :
    sumL xs (fun a => sumL ys (f a)) = sumL ys (fun b => sumL xs (fun a => f a b)) := by
  induction xs with
  | nil => simp only [sumL, const]; grind
  | cons a xs ih => simp only [sumL, add, ih]

theorem append (xs ys : List α) (f : α → R) :
    sumL (xs++ys) f = sumL xs f + sumL ys f := by
  induction xs with
  | nil => simp [sumL]; grind
  | cons a xs ih => simp [sumL, ih]; grind

theorem map (xs : List α) (g : α → β) (f : β → R) :
    sumL (xs.map g) f = sumL xs (fun a => f (g a)) := by
  induction xs <;> simp [sumL, *]

theorem cube_succ {n} (f : Bits (n+1) → R) :
    sumL (cube (n+1)) f =
      sumL (cube n) (fun x => f (cons false x)) + sumL (cube n) (fun x => f (cons true x)) := by
  simp [cube, append, map]

theorem select {n} (s : Bits n) (f : Bits n → R) :
    sumL (cube n) (fun x => if x=s then f x else 0) = f s := by
  classical
  induction n with
  | zero =>
    have h : Fin.elim0 = s := funext (fun i => Fin.elim0 i)
    simp [cube, sumL, h, Semiring.add_zero]
  | succ n ih =>
    conv => lhs; rw [← cons_eta s]
    rw [cube_succ]
    cases hs : s 0 <;> simp [cons_eq, ih, const, Semiring.mul_zero,
      AddCommMonoid.zero_add, Semiring.add_zero]
    all_goals rw [← hs, cons_eta]

theorem select_list [DecidableEq α] (xs : List α) (nd : xs.Nodup) (s : α) (f : α → R) :
    sumL xs (fun x => if x=s then f x else 0) = if s ∈ xs then f s else 0 := by
  induction xs with
  | nil => simp [sumL]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    rw [sumL, ih ht]
    by_cases h : a=s
    · subst s; simp [ha, Semiring.add_zero]
    · simp [h, Ne.symm h, AddCommMonoid.zero_add]

end Sum

@[simp] theorem cube_length (n : Nat) : (cube n).length = 2^n := by
  induction n <;> simp [cube, *, Nat.pow_succ] <;> omega

def prodC {R : Type} [CommRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 1
  | n+1, f => f 0 * @prodC R _ n (fun i => f i.succ)

theorem separable {R} [CommRing R] {n} (f : Fin n → Bool → R) :
    sumL (cube n) (fun x => prodC (fun i => f i (x i))) =
      prodC (fun i => f i false + f i true) := by
  induction n with
  | zero => simp [cube, sumL, prodC, Semiring.add_zero]
  | succ n ih =>
    rw [Sum.cube_succ]
    simp only [prodC, cons_zero, cons_succ, Sum.mul, ih]; grind

theorem prod_mul {R} [CommRing R] {n} (f g : Fin n → R) :
    prodC (fun i => f i * g i) = prodC f * prodC g := by
  induction n with
  | zero => simp only [prodC]; grind
  | succ n ih => simp only [prodC, ih]; grind

theorem prod_const {R} [CommRing R] (n : Nat) (c : R) :
    prodC (fun _ : Fin n => c) = c^n := by
  induction n with
  | zero => simp [prodC, Semiring.pow_zero]
  | succ n ih => simp only [prodC, ih, Semiring.pow_succ]; grind

def dot : {n : Nat} → Bits n → Bits n → Bool
  | 0, _, _ => false
  | n+1, x, y => (x 0 && y 0) ^^ @dot n (fun i => x i.succ) (fun i => y i.succ)

def bx {n} (x y : Bits n) : Bits n := fun i => x i ^^ y i
def zeroBits (n : Nat) : Bits n := fun _ => false
def act {t w} (M : Rows t w) (x : Bits w) : Bits t := fun j => dot (M j) x
def tr {t w} (M : Rows t w) : Rows w t := fun i j => M j i

theorem dot_comm {n} (x y : Bits n) : dot x y = dot y x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, Bool.and_comm (x 0), ih (fun i => x i.succ)]

theorem dot_add {n} (x y z : Bits n) : dot (bx x y) z = (dot x z ^^ dot y z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, bx]
    rw [show dot (fun i : Fin n => x i.succ ^^ y i.succ) (fun i => z i.succ) = _ from
      ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)]
    generalize dot (fun i : Fin n => x i.succ) (fun i => z i.succ) = a
    generalize dot (fun i : Fin n => y i.succ) (fun i => z i.succ) = b
    cases x 0 <;> cases y 0 <;> cases z 0 <;> cases a <;> cases b <;> rfl

@[simp] theorem dot_zero {n} (x : Bits n) : dot (zeroBits n) x = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, zeroBits, Bool.false_and, Bool.false_xor]; exact ih _

theorem dot_scaled {n} (b : Bool) (x y : Bits n) :
    dot (fun i => b && x i) y = (b && dot x y) := by
  cases b <;> simp
  exact dot_zero y

theorem transpose_pair {t w} (M : Rows t w) (s : Bits t) (x : Bits w) :
    dot (act (tr M) s) x = dot s (act M x) := by
  induction t with
  | zero => exact dot_zero x
  | succ t ih =>
    change dot (bx (fun i => M 0 i && s 0)
      (act (tr (fun j : Fin t => M j.succ)) (fun j => s j.succ))) x = _
    rw [dot_add, ih]
    simp only [Bool.and_comm _ (s 0), dot_scaled, dot, act]
    rfl

def sign (b : Bool) : C8 := if b then -1 else 1
theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem sign_product {n} (x y : Bits n) :
    sign (dot x y) = prodC (fun i => sign (x i && y i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, prodC, sign_xor, ih]

theorem orthogonal {n} (x y : Bits n) :
    sumL (cube n) (fun v => sign (dot x v) * sign (dot y v)) =
      if x=y then (2:C8)^n else 0 := by
  classical
  induction n with
  | zero =>
    have h : x=y := funext (fun i => Fin.elim0 i)
    simp [cube, sumL, dot, h, sign, Semiring.pow_zero]; grind
  | succ n ih =>
    let X := fun i : Fin n => x i.succ
    let Y := fun i : Fin n => y i.succ
    have ev (b : Bool) :
        sumL (cube n) (fun v => sign (dot x (cons b v))*sign (dot y (cons b v))) =
          (sign (x 0 && b)*sign (y 0 && b)) * (if X=Y then (2:C8)^n else 0) := by
      rw [← ih, ← Sum.mul]
      apply Sum.congr; intro v
      simp only [dot, cons_zero, cons_succ, sign_xor, X, Y]; grind
    have eqv : x=y ↔ x 0=y 0 ∧ X=Y := by
      conv => lhs; rw [← cons_eta x, ← cons_eta y, cons_eq]
    rw [Sum.cube_succ, ev, ev]; simp only [eqv]
    cases x 0 <;> cases y 0 <;> by_cases h : X=Y <;>
      simp [h, sign, Semiring.pow_succ] <;> grind

end CharacterSumProofs
