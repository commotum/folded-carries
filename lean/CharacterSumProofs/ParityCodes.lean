import CharacterSumProofs.Finite

namespace CharacterSumProofs
open Lean.Grind
open scoped Classical

def phase (c : C8) (b : Bool) := if b then c else 1

private theorem local_walsh (c : C8) (b : Bool) :
    (1 + sign false*c)*sign (false && b) + (1+sign true*c)*sign (true && b) =
      2*phase c b := by cases b <;> simp [phase, sign] <;> grind

/-- Fourier inversion on each row, followed by the transpose pairing. -/
theorem twisted_macwilliams {t w} (M : Rows t w) (k : Fin t → Fin 8) (y : Bits w) :
    (2:C8)^w * sumL (cube t) (fun s =>
      if act (tr M) s = y then prodC (fun j => 1+sign (s j)*C8.zeta^(k j).val) else 0) =
    (2:C8)^t * sumL (cube w) (fun x => sign (dot y x) *
      prodC (fun j => phase (C8.zeta^(k j).val) (act M x j))) := by
  let c := fun j => C8.zeta^(k j).val
  let b := fun (s : Bits t) => prodC (fun j => 1+sign (s j)*c j)
  have localSum (x : Bits w) :
      sumL (cube t) (fun s => b s * sign (dot (act (tr M) s) x)) =
        (2:C8)^t * prodC (fun j => phase (c j) (act M x j)) := by
    simp only [b, transpose_pair, sign_product, ← prod_mul]
    rw [separable (fun i a => (1+sign a*c i)*sign (a && act M x i))]
    simp only [local_walsh]
    rw [prod_mul, prod_const]
  rw [← Sum.mul, ← Sum.mul]
  calc
    _ = sumL (cube t) (fun s => sumL (cube w) (fun x =>
          sign (dot y x)*(b s*sign (dot (act (tr M) s) x)))) := by
      apply Sum.congr; intro s
      have hor := orthogonal (act (tr M) s) y
      have hrew : (fun x => sign (dot y x)*(b s*sign (dot (act (tr M) s) x))) =
          fun x => b s*(sign (dot (act (tr M) s) x)*sign (dot y x)) := by funext; grind
      rw [hrew, Sum.mul, hor]
      split <;> simp_all [b,c] <;> grind
    _ = _ := by
      rw [Sum.swap]; apply Sum.congr; intro x
      rw [Sum.mul, localSum]; dsimp [c]; grind

/-- A nonnegative difference is certified as a finite sum of Hermitian squares. -/
inductive PosSq : C8 → Prop
  | zero : PosSq 0
  | square (x : C8) : PosSq (C8.conj x*x)
  | add {x y} : PosSq x → PosSq y → PosSq (x+y)

private theorem transfer {a b : C8} (h : PosSq a) (e : a=b) : PosSq b := e ▸ h

def absSq (z : C8) := C8.conj z*z

@[simp] theorem conj_sub (x y : C8) : C8.conj (x-y) = C8.conj x - C8.conj y := by
  apply C8.ext <;> change _ = _ <;> simp [C8.conj, HSub.hSub, Sub.sub] <;> grind

private theorem cross_squares (z : C8) (xs : List C8) :
    PosSq (OfNat.ofNat xs.length*absSq z + sumL xs absSq -
      C8.conj z*sumL xs id - C8.conj (sumL xs id)*z) := by
  induction xs with
  | nil =>
    have h : C8.conj 0 = 0 := rfl
    simp only [List.length_nil, sumL, h]
    exact transfer PosSq.zero (by grind)
  | cons a xs ih =>
    have h := PosSq.add (PosSq.square (z-a)) ih
    rw [List.length_cons, Semiring.ofNat_succ, sumL, sumL, C8.conj_add]
    simp only [conj_sub, absSq, id_eq] at *
    exact transfer h (by grind)

theorem finite_cauchy_schwarz (xs : List C8) :
    PosSq (OfNat.ofNat xs.length * sumL xs absSq - absSq (sumL xs id)) := by
  induction xs with
  | nil => exact PosSq.zero
  | cons z xs ih =>
    have h := PosSq.add (cross_squares z xs) ih
    rw [List.length_cons, Semiring.ofNat_succ, sumL, sumL]
    simp only [id_eq, absSq, C8.conj_add] at *
    exact transfer h (by grind)

theorem parity_envelope (fiber : List C8) (h : Nat) (size : fiber.length = 2^h) :
    PosSq ((2:C8)^h*sumL fiber absSq - absSq (sumL fiber id)) := by
  have hn (h : Nat) : OfNat.ofNat (α := C8) (2^h) = (2:C8)^h := by
    induction h with
    | zero => rfl
    | succ j ih => rw [Nat.pow_succ, Semiring.ofNat_mul, ih, Semiring.pow_succ]
  have hp := finite_cauchy_schwarz fiber
  rw [size, hn] at hp
  exact hp

private theorem cube_translate {n} (x : Bits n) (f : Bits n → Int) :
    sumL (cube n) (fun s => f (bx s x))=sumL (cube n) f := by
  induction n with
  | zero => simp [cube,sumL,show bx Fin.elim0 x=Fin.elim0 from funext (fun i => Fin.elim0 i)]
  | succ n ih =>
    let tail := fun i : Fin n => x i.succ
    have consShift (b : Bool) (v : Bits n) :
        bx (cons b v) x=cons (b ^^ x 0) (bx v tail) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [Sum.cube_succ,Sum.cube_succ]
    simp only [consShift]
    rw [ih tail (fun s => f (cons (false ^^ x 0) s)),ih tail (fun s => f (cons (true ^^ x 0) s))]
    cases x 0 <;> simp <;> omega

private theorem fiber_count {α} (xs : List α) (p : α → Bool) :
    ((xs.filter p).length : Int)=sumL xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h,sumL,ih] <;> omega

noncomputable def codeFiber {t w} (M : Rows t w) (y : Bits w) :=
  (cube t).filter (fun s => decide (act (tr M) s=y))

theorem coset_size {t w} (M : Rows t w) (u : Bits t) :
    (codeFiber M (act (tr M) u)).length=(codeFiber M (zeroBits w)).length := by
  let A := act (tr M)
  have linear (s : Bits t) : A (bx s u)=bx (A s) (A u) := by
    funext j; change dot _ (bx s u)=_
    rw [dot_comm,dot_add]; simp only [bx,A,act,dot_comm _ ((tr M) j)]
  have cond (s : Bits t) : A (bx s u)=A u ↔ A s=zeroBits w := by
    rw [linear]
    constructor
    · intro he; funext j
      have := congrFun he j
      change (A s j ^^ A u j)=A u j at this
      change A s j=false
      revert this; cases A s j <;> cases A u j <;> decide
    · intro he; rw [he]; funext j; simp [bx,zeroBits]
  have e := cube_translate u (fun v => if A v=A u then (1:Int) else 0)
  simp only [cond] at e
  unfold codeFiber
  apply Int.ofNat_inj.mp
  rw [fiber_count,fiber_count]
  simpa only [decide_eq_true_eq] using e.symm

/-- p and Q have the same squared denominator. The weights may include any common scaling. -/
theorem macwilliams_probability_envelope {t w} (M : Rows t w) (h : Nat)
    (dimension : (codeFiber M (zeroBits w)).length=2^h) (y : Bits w) (b : Bits t → C8) :
    let fiber := codeFiber M y
    PosSq ((2:C8)^h * sumL fiber (fun s => absSq (b s)) - absSq (sumL fiber b)) := by
  intro fiber
  by_cases hy : ∃ s, act (tr M) s=y
  · obtain ⟨u,hu⟩ := hy
    have size : (fiber.map b).length=2^h := by
      rw [List.length_map]; dsimp only [fiber]; rw [← hu,coset_size,dimension]
    simpa only [Sum.map,id_eq] using parity_envelope (fiber.map b) h size
  · have nil : fiber=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro s hs; have ha := (List.mem_filter.mp hs).2
      exact hy ⟨s,of_decide_eq_true ha⟩
    rw [nil]; simp only [sumL,Semiring.mul_zero]
    exact PosSq.zero

def squareBit (f b : Bool) : C8 := phase C8.zeta b * phase C8.zeta (b ^^ f)
theorem square_flip (b : Bool) : squareBit true b = C8.zeta ∧
    squareBit false b = phase (C8.zeta^2) b := by cases b <;> decide

def localSquare (f y : Bool) : C8 :=
  if f then (if y then 0 else 2*C8.zeta) else 1+sign y*C8.zeta^2

theorem square_low_rank_formula {n h} (U : Rows n h) (V : Rows h n) (y : Bits n) :
    (2:C8)^h * sumL (cube n) (fun x => sign (dot y x) *
      prodC (fun i => squareBit (act U (act V x) i) (x i))) =
    sumL (cube h) (fun s => sumL (cube h) (fun t => sign (dot s t) *
      prodC (fun i => localSquare (act U s i) (bx y (act (tr V) t) i)))) := by
  let F := fun (s : Bits h) (x : Bits n) => prodC (fun i => squareBit (act U s i) (x i))
  let G := fun (s t : Bits h) (x : Bits n) =>
    sign (dot s t)*(sign (dot (act V x) t)*(sign (dot y x)*F s x))
  have eliminate (x : Bits n) : sumL (cube h) (fun s => sumL (cube h) (fun t => G s t x)) =
      (2:C8)^h*(sign (dot y x)*F (act V x) x) := by
    calc
      _ = sumL (cube h) (fun s => if s=act V x then (2:C8)^h*(sign (dot y x)*F s x) else 0) := by
        apply Sum.congr; intro s
        have eqn : (fun t => G s t x) = fun t =>
            (sign (dot y x)*F s x)*(sign (dot s t)*sign (dot (act V x) t)) := by
          funext t; dsimp [G]; grind
        rw [eqn, Sum.mul, orthogonal]; split <;> grind
      _ = _ := Sum.select _ _
  have one (f y : Bool) : sign (y && false)*squareBit f false +
      sign (y && true)*squareBit f true = localSquare f y := by cases f <;> cases y <;> decide
  rw [← Sum.mul]
  change sumL (cube n) (fun x => (2:C8)^h*(sign (dot y x)*F (act V x) x)) = _
  rw [Sum.congr (cube n) (fun x => (eliminate x).symm)]
  rw [Sum.swap]; apply Sum.congr; intro s
  rw [Sum.swap]; apply Sum.congr; intro t
  have eqn : G s t = fun x => sign (dot s t) *
      (sign (dot (bx y (act (tr V) t)) x)*F s x) := by
    funext x
    simp only [G, dot_add, sign_xor, transpose_pair, dot_comm t (act V x)]
    grind
  rw [eqn, Sum.mul]
  simp only [F, sign_product, ← prod_mul]
  rw [separable (fun i b => sign (bx y (act (tr V) t) i && b)*squareBit (act U s i) b)]
  simp only [one]

theorem gr8_quadratic_expansion {R} [CommRing R] (U V : R) :
    (U+2*V)^2 = U^2+4*(U*V+V^2) ∧ 2*(U+2*V) = 2*U+4*V := by
  constructor <;> grind

theorem gr8_mod_eight {R} [CommRing R] (U V : R) :
    (∃ k : R, (U+2*V)^2-(U^2+4*(U*V+V^2)) = 8*k) ∧
    (∃ k : R, 2*(U+2*V)-(2*U+4*V) = 8*k) :=
  ⟨⟨0,by grind⟩,⟨0,by grind⟩⟩

theorem gr8_two_digit_forcing {n} (G : Rows n n) (inv : Bits n → Bits n)
    (leftInv : ∀ x, inv (act G x) = x) (rightInv : ∀ d, act G (inv d) = d) (u d : Bits n) :
    sumL (cube n) (fun v => sign (dot (bx (act G u) d) v)) =
      if u=inv d then (2:C8)^n else 0 := by
  have hiff : act G u=d ↔ u=inv d := ⟨fun h => by rw [← leftInv u,h], fun h => h ▸ rightInv d⟩
  simp only [dot_add, sign_xor, orthogonal, hiff]

theorem gr8_flat_numerator {n} (G : Rows n n) (inv : Bits n → Bits n)
    (l : ∀ x, inv (act G x)=x) (r : ∀ d, act G (inv d)=d)
    (p : Bits n → C8) (unit : ∀ u, absSq (p u)=1) (d : Bits n) :
    absSq (sumL (cube n) (fun u => p u * sumL (cube n)
      (fun v => sign (dot (bx (act G u) d) v)))) = (2:C8)^n*(2:C8)^n := by
  simp only [gr8_two_digit_forcing G inv l r]
  have extract (u : Bits n) : p u*(if u=inv d then (2:C8)^n else 0) =
      if u=inv d then (2:C8)^n*p u else 0 := by split <;> grind
  simp only [extract, Sum.select, absSq, C8.conj_mul]
  have hc (n : Nat) : C8.conj ((2:C8)^n) = (2:C8)^n := by
    induction n with
    | zero => rfl
    | succ j ih => rw [Semiring.pow_succ, C8.conj_mul, ih]; rfl
  have := unit (inv d)
  unfold absSq at this
  rw [hc]; grind

theorem absSq_zeta_pow (k : Nat) : absSq (C8.zeta^k)=1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have un : C8.conj C8.zeta*C8.zeta=1 := by decide
    unfold absSq at *
    rw [Semiring.pow_succ,C8.conj_mul]; grind

theorem gr8_flat_probability {n} (G : Rows n n) (inv : Bits n → Bits n)
    (l : ∀ x, inv (act G x)=x) (r : ∀ d, act G (inv d)=d)
    (k : Bits n → Fin 8) (d : Bits n) :
    absSq (sumL (cube n) (fun u => C8.zeta^(k u).val * sumL (cube n)
      (fun v => sign (dot (bx (act G u) d) v)))) = (2:C8)^(2*n) := by
  rw [gr8_flat_numerator G inv l r (fun u => C8.zeta^(k u).val) (fun u => absSq_zeta_pow _) d,
    show 2*n=n+n by omega, Semiring.pow_add]

end CharacterSumProofs
