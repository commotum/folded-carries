import CharacterSumProofs.ParityCodes

namespace CharacterSumProofs
open Lean.Grind
open scoped Classical

/-- Exhaustive row-major enumeration of all binary matrices. -/
def matrices (w : Nat) : (t : Nat) → List (Rows t w)
  | 0 => [Fin.elim0]
  | t+1 => (cube w).flatMap (fun a => (matrices w t).map (cons a))

private theorem sum_flat {α β} (xs : List α) (g : α → List β) (f : β → C8) :
    sumL (xs.flatMap g) f = sumL xs (fun a => sumL (g a) f) := by
  induction xs <;> simp [sumL, Sum.append, *]

theorem matrix_separable {w t} (f : Fin t → Bits w → C8) :
    sumL (matrices w t) (fun A => prodC (fun i => f i (A i))) =
    prodC (fun i => sumL (cube w) (f i)) := by
  induction t with
  | zero => simp [matrices,prodC,sumL,Semiring.add_zero]
  | succ t ih =>
    simp only [matrices,sum_flat,Sum.map,prodC,cons_zero,cons_succ,Sum.mul,ih]
    rw [C8.mul_comm, ← Sum.mul]; apply Sum.congr; intro; grind

@[simp] theorem matrices_length (w t : Nat) : (matrices w t).length=2^(w*t) := by
  induction t with
  | zero => simp [matrices]
  | succ t ih =>
    have copies (xs : List (Bits w)) (k : Nat) : (xs.map (fun _ => k)).sum=xs.length*k := by
      induction xs <;> simp [Nat.succ_mul, *] <;> omega
    simp [matrices, List.length_flatMap, ih, Nat.mul_succ, Nat.pow_add,Nat.mul_comm]
    rw [copies,cube_length]

/-- Summing a singleton indicator witnesses that each matrix is enumerated exactly once. -/
theorem matrix_select {t w} (A : Rows t w) (f : Rows t w → C8) :
    sumL (matrices w t) (fun B => if B=A then f B else 0)=f A := by
  induction t with
  | zero =>
    have h : Fin.elim0=A := funext (fun i => Fin.elim0 i)
    simp [matrices,sumL,h,Semiring.add_zero]
  | succ t ih =>
    let tail := fun i : Fin t => A i.succ
    have eqv (a : Bits w) (B : Rows t w) : cons a B=A ↔ a=A 0 ∧ B=tail := by
      conv => lhs; rhs; rw [← cons_eta A]
      exact cons_eq
    simp only [matrices,sum_flat,Sum.map,eqv]
    have row (a : Bits w) :
        sumL (matrices w t) (fun B => if a=A 0 ∧ B=tail then f (cons a B) else 0) =
        if a=A 0 then f (cons a tail) else 0 := by
      by_cases h : a=A 0
      · simp only [h,true_and,if_true,ih]
      · simp only [h,false_and,if_false,Sum.const,Semiring.mul_zero]
    simp only [row,Sum.select,tail,cons_eta]

def qSize (n : Nat) := (2:C8)^n
def phaseWeight {n} (x : Bits n) := prodC (fun i => phase C8.zeta (x i))
def phaseSum (n : Nat) := (1+C8.zeta)^n
def raw {n} (A : Rows n n) := sumL (cube n) (fun x => phaseWeight x * phaseWeight (act A x))

theorem num_pow_two (n : Nat) : OfNat.ofNat (α := C8) (2^n) = qSize n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,Semiring.ofNat_mul,ih]; rfl

theorem sum_weight (n : Nat) : sumL (cube n) phaseWeight = phaseSum n := by
  unfold phaseWeight
  rw [separable (fun _ b => phase C8.zeta b)]
  exact prod_const n (1+C8.zeta)

@[simp] theorem phase_zero (n : Nat) : phaseWeight (zeroBits n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 1*phaseWeight (zeroBits n)=1; rw [ih]; rfl

theorem phase_unit {n} (x : Bits n) : absSq (phaseWeight x)=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change C8.conj (phase C8.zeta (x 0)*phaseWeight (fun i => x i.succ)) *
        (phase C8.zeta (x 0)*phaseWeight (fun i => x i.succ)) = 1
    have h := ih (fun i => x i.succ)
    unfold absSq at h
    have unit (b : Bool) : C8.conj (phase C8.zeta b) * phase C8.zeta b=1 := by cases b <;> decide
    rw [C8.conj_mul]; have := unit (x 0); grind

theorem conj_sum {α} (xs : List α) (f : α → C8) :
    C8.conj (sumL xs f) = sumL xs (fun x => C8.conj (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumL, C8.conj_add, ih]

theorem conj_q (n : Nat) : C8.conj (qSize n)=qSize n := by
  induction n with
  | zero => rfl
  | succ n ih => change C8.conj (qSize n*2)=qSize n*2; rw [C8.conj_mul,ih]; rfl

private theorem pow_iter (a : C8) (n t : Nat) : (a^n)^t=a^(n*t) := by
  induction t with
  | zero => simp [Semiring.pow_zero]
  | succ t ih => rw [Semiring.pow_succ,ih,Nat.mul_succ,Semiring.pow_add]

theorem row_char {n} (x : Bits n) (hx : x≠zeroBits n) :
    sumL (cube n) (fun a => sign (dot x a))=0 := by
  have h := orthogonal x (zeroBits n)
  simpa only [dot_zero,sign, Bool.false_eq_true,if_false,Semiring.mul_one,hx] using h

private theorem fourier_bit (b : Bool) (c : C8) :
    2*phase c b=(1+c)+(1-c)*sign b := by cases b <;> simp [phase,sign] <;> grind

private theorem row_one {n} (x : Bits n) (hx : x≠zeroBits n) (c : C8) :
    2*sumL (cube n) (fun a => phase c (dot a x))=qSize n*(1+c) := by
  rw [← Sum.mul]
  simp only [fourier_bit,Sum.add,Sum.const,Sum.mul,dot_comm _ x,
    row_char x hx]
  rw [cube_length,num_pow_two]; grind

private theorem row_pair {n} (x y : Bits n) (hx : x≠zeroBits n) (hy : y≠zeroBits n)
    (hxy : x≠y) (c d : C8) :
    4*sumL (cube n) (fun a => phase c (dot a x)*phase d (dot a y))=qSize n*((1+c)*(1+d)) := by
  have expand (a : Bits n) :
      4*(phase c (dot a x)*phase d (dot a y)) =
        (1+c)*(1+d) + ((1-c)*(1+d))*sign (dot x a) +
        ((1+c)*(1-d))*sign (dot y a) + ((1-c)*(1-d))*(sign (dot x a)*sign (dot y a)) := by
    rw [dot_comm a x,dot_comm a y]
    have := fourier_bit (dot x a) c; have := fourier_bit (dot y a) d; grind
  rw [← Sum.mul]
  simp only [expand,Sum.add,Sum.const,Sum.mul,row_char x hx,
    row_char y hy,orthogonal,if_neg hxy]
  rw [cube_length,num_pow_two]; grind

def wordPhase {n} (c : C8) (x : Bits n) := prodC (fun i => phase c (x i))

theorem matrix_one {n t} (x : Bits n) (hx : x≠zeroBits n) (c : C8) :
    qSize t * sumL (matrices n t) (fun A => wordPhase c (act A x)) = qSize (n*t)*(1+c)^t := by
  unfold wordPhase act
  rw [matrix_separable (fun _ a => phase c (dot a x)), prod_const]
  change (2:C8)^t*_ = _
  rw [← CommSemiring.mul_pow,row_one x hx,CommSemiring.mul_pow]
  unfold qSize; rw [pow_iter]

private theorem four_pow (t : Nat) : qSize t*qSize t=(4:C8)^t := by
  unfold qSize; rw [← CommSemiring.mul_pow]; rfl

theorem matrix_pair {n t} (x y : Bits n) (hx : x≠zeroBits n) (hy : y≠zeroBits n)
    (hxy : x≠y) (c d : C8) :
    qSize t*qSize t * sumL (matrices n t) (fun A => wordPhase c (act A x)*wordPhase d (act A y)) =
    qSize (n*t)*((1+c)^t*(1+d)^t) := by
  unfold wordPhase act
  simp only [← prod_mul]
  rw [matrix_separable (fun _ a => phase c (dot a x)*phase d (dot a y)),prod_const,four_pow,
    ← CommSemiring.mul_pow,row_pair x y hx hy hxy,CommSemiring.mul_pow,CommSemiring.mul_pow]
  unfold qSize; rw [pow_iter]

/-- An indicator of a prescribed output bit, represented in the coefficient ring. -/
private def hit (u v : Bool) : C8 := if u=v then 1 else 0

private theorem row_hit_pair {n} (x y : Bits n) (hx : x≠zeroBits n) (hy : y≠zeroBits n)
    (hxy : x≠y) (u v : Bool) :
    4*sumL (cube n) (fun a => hit (dot a x) u*hit (dot a y) v)=qSize n := by
  have bit (a b) : 2*hit a b=1+sign b*sign a := by cases a <;> cases b <;> decide
  have expand (a : Bits n) : 4*(hit (dot a x) u*hit (dot a y) v) =
      1+sign u*sign (dot x a)+sign v*sign (dot y a)+
      (sign u*sign v)*(sign (dot x a)*sign (dot y a)) := by
    rw [dot_comm a x,dot_comm a y]
    have := bit (dot x a) u; have := bit (dot y a) v; grind
  rw [← Sum.mul]; simp only [expand,Sum.add,Sum.const,Sum.mul,row_char x hx,row_char y hy,
    orthogonal,if_neg hxy]; rw [cube_length,num_pow_two]; grind

private theorem hit_word {n} (a u : Bits n) :
    prodC (fun i => hit (a i) (u i)) = if a=u then 1 else 0 := by
  induction n with
  | zero => simp [prodC,show a=u from funext (fun i => Fin.elim0 i)]
  | succ n ih =>
    have eqv : a=u ↔ a 0=u 0 ∧ (fun i : Fin n => a i.succ)=(fun i => u i.succ) := by
      conv => lhs; rw [← cons_eta a,← cons_eta u,cons_eq]
    rw [prodC,ih,hit]; simp only [eqv]; split <;> split <;> simp_all <;> grind

/-- Two distinct nonzero inputs have independent uniform images, for every pair of target words. -/
theorem matrix_pair_uniform {w t} (x y : Bits w) (hx : x≠zeroBits w) (hy : y≠zeroBits w)
    (hxy : x≠y) (u v : Bits t) :
    qSize t*qSize t * sumL (matrices w t) (fun A =>
      if act A x=u ∧ act A y=v then (1:C8) else 0) = qSize (w*t) := by
  have indicator (A : Rows t w) : (if act A x=u ∧ act A y=v then (1:C8) else 0) =
      prodC (fun i => hit (dot (A i) x) (u i)*hit (dot (A i) y) (v i)) := by
    rw [prod_mul]
    change _ = prodC (fun i => hit (act A x i) (u i))*prodC (fun i => hit (act A y i) (v i))
    rw [hit_word,hit_word]
    by_cases p : act A x=u <;> by_cases q : act A y=v <;> simp [p,q] <;> grind
  simp only [indicator]
  rw [matrix_separable (fun i a => hit (dot a x) (u i)*hit (dot a y) (v i)),four_pow,
    ← prod_const, ← prod_mul]
  simp only [row_hit_pair x y hx hy hxy,prod_const,qSize,pow_iter]

private theorem conj_word {n} (c : C8) (x : Bits n) :
    C8.conj (wordPhase c x)=wordPhase (C8.conj c) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change C8.conj (phase c (x 0)*wordPhase c (fun i => x i.succ)) = _*_
    rw [C8.conj_mul,ih]
    have h (b) : C8.conj (phase c b)=phase (C8.conj c) b := by cases b <;> rfl
    rw [h]; rfl

theorem sum_except_zero {n} (f : Bits n → C8) :
    sumL (cube n) (fun x => if x=zeroBits n then 0 else f x) =
      sumL (cube n) f - f (zeroBits n) := by
  have splitF (x : Bits n) : f x = (if x=zeroBits n then f x else 0) +
      (if x=zeroBits n then 0 else f x) := by split <;> grind
  have e := Sum.congr (cube n) splitF
  rw [Sum.add,Sum.select] at e; grind

private theorem const_on_matrices (n : Nat) (c : C8) :
    sumL (matrices n n) (fun _ => c) = qSize (n*n)*c := by
  rw [Sum.const,matrices_length,num_pow_two]

private theorem act_zero {n t} (A : Rows t n) : act A (zeroBits n)=zeroBits t := by
  funext i; exact (dot_comm _ _).trans (dot_zero _)

def meanNumerator (n : Nat) := phaseSum n*phaseSum n + qSize n-phaseSum n
noncomputable def centered {n} (A : Rows n n) (x : Bits n) :=
  if x=zeroBits n then 0 else phaseWeight x * (qSize n*phaseWeight (act A x)-phaseSum n)

private theorem sum_sub {α} (xs : List α) (f g : α → C8) :
    sumL xs (fun a => f a-g a)=sumL xs f-sumL xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sumL,ih]; grind

private theorem centered_sum {n} (A : Rows n n) :
    sumL (cube n) (centered A) = qSize n*raw A-meanNumerator n := by
  unfold centered
  rw [sum_except_zero]
  have regroup (x : Bits n) :
      phaseWeight x*(qSize n*phaseWeight (act A x)-phaseSum n) =
        qSize n*(phaseWeight x*phaseWeight (act A x))-phaseSum n*phaseWeight x := by grind
  simp only [regroup,sum_sub,Sum.mul,sum_weight,act_zero,phase_zero,meanNumerator,raw]
  grind

private theorem centered_mean {n} (x : Bits n) :
    sumL (matrices n n) (fun A => centered A x)=0 := by
  by_cases hx : x=zeroBits n
  · simp only [centered,if_pos hx,const_on_matrices]; grind
  · simp only [centered,if_neg hx,Sum.mul,sum_sub,const_on_matrices]
    have e := matrix_one (t:=n) x hx C8.zeta
    change qSize n*sumL (matrices n n) (fun A => phaseWeight (act A x))=qSize (n*n)*phaseSum n at e
    rw [e]; grind

private theorem conj_phase_sum (n) : C8.conj (phaseSum n)=(1+C8.conj C8.zeta)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change C8.conj (phaseSum n*(1+C8.zeta))=_
    rw [C8.conj_mul,ih,C8.conj_add,Semiring.pow_succ]; rfl

private theorem covariance {n} (x y : Bits n) (hx : x≠zeroBits n) (hy : y≠zeroBits n) :
    sumL (matrices n n) (fun A => C8.conj (centered A x)*centered A y) =
      if y=x then qSize (n*n)*(qSize n*qSize n-absSq (phaseSum n)) else 0 := by
  let q := qSize n
  let N := qSize (n*n)
  let H := phaseSum n
  let X := fun A : Rows n n => phaseWeight (act A x)
  let Y := fun A : Rows n n => phaseWeight (act A y)
  have mx := matrix_one (t:=n) x hx C8.zeta
  change q*sumL (matrices n n) X=N*H at mx
  have mc := congrArg C8.conj mx
  simp only [C8.conj_mul,conj_q,conj_sum,q,N] at mc
  have my := matrix_one (t:=n) y hy C8.zeta
  change q*sumL (matrices n n) Y=N*H at my
  have expand (A : Rows n n) : C8.conj (centered A x)*centered A y =
    (C8.conj (phaseWeight x)*phaseWeight y) *
    ((q*q)*(C8.conj (X A)*Y A) - H*(q*C8.conj (X A))-C8.conj H*(q*Y A)+absSq H) := by
      simp only [centered,if_neg hx,if_neg hy,C8.conj_mul,conj_sub,conj_q,X,Y,q,H,absSq]; grind
  simp only [expand,Sum.mul,Sum.add,sum_sub,const_on_matrices]
  by_cases he : y=x
  · subst y
    have hu (A : Rows n n) : C8.conj (X A)*Y A=1 := phase_unit _
    simp only [hu,const_on_matrices]
    have un := phase_unit x; unfold absSq at un
    dsimp only [q,N] at *
    rw [mc,my,un]; unfold absSq; grind
  · have pair := matrix_pair (t:=n) x y hx hy (Ne.symm he) (C8.conj C8.zeta) C8.zeta
    simp only [← conj_word, ← conj_phase_sum ] at pair
    change q*q*sumL (matrices n n) (fun A => C8.conj (X A)*Y A)=N*(C8.conj H*H) at pair
    simp only [if_neg he]
    dsimp only [q,N] at *
    rw [mc,my,pair]; unfold absSq; grind

private theorem covariance_row {n} (x : Bits n) :
    sumL (cube n) (fun y => sumL (matrices n n) (fun A => C8.conj (centered A x)*centered A y)) =
    if x=zeroBits n then 0 else qSize (n*n)*(qSize n*qSize n-absSq (phaseSum n)) := by
  by_cases hx : x=zeroBits n
  · subst x
    have h (A : Rows n n) : centered A (zeroBits n)=0 := by simp [centered]
    simp only [h,show C8.conj 0=0 from rfl,Semiring.zero_mul,Sum.const,Semiring.mul_zero,if_true]
  · rw [if_neg hx, ← Sum.select x (fun _ => qSize (n*n)*(qSize n*qSize n-absSq (phaseSum n)))]
    apply Sum.congr; intro y
    by_cases hy : y=zeroBits n
    · subst y
      have h (A : Rows n n) : centered A (zeroBits n)=0 := by simp [centered]
      simp only [h,Semiring.mul_zero,Sum.const,if_neg (Ne.symm hx)]
    · exact covariance x y hx hy

private theorem outer_square {α} (xs : List α) (f : α → C8) :
    absSq (sumL xs f) = sumL xs (fun x => sumL xs (fun y => C8.conj (f x)*f y)) := by
  simp only [Sum.mul, absSq, conj_sum]
  rw [C8.mul_comm, ← Sum.mul]; apply Sum.congr; intro; grind

/-- Both formulas use Z = raw/q and μ = phaseSum/q. -/
theorem random_square_t_code_moments (n : Nat) :
    let q := qSize n
    let N := qSize (n*n)
    let H := phaseSum n
    let m := meanNumerator n
    q*sumL (matrices n n) raw=N*m ∧
      sumL (matrices n n) (fun A => absSq (q*raw A-m))=N*(q-1)*(q*q-absSq H) := by
  intro q N H m
  constructor
  · have e : sumL (matrices n n) (fun A => sumL (cube n) (centered A))=0 := by
      rw [Sum.swap]; simp only [centered_mean,Sum.const,Semiring.mul_zero]
    simp only [centered_sum,sum_sub,Sum.mul,const_on_matrices] at e
    dsimp only [q,N,m]; grind
  · change sumL (matrices n n) (fun A => absSq (qSize n*raw A-meanNumerator n))=_
    simp only [← centered_sum,outer_square]
    rw [Sum.swap]
    have row (x : Bits n) :
        sumL (matrices n n) (fun A => sumL (cube n) (fun y => C8.conj (centered A x)*centered A y)) =
        if x=zeroBits n then 0 else N*(q*q-absSq H) := by
      rw [Sum.swap]; exact covariance_row x
    simp only [row,sum_except_zero,Sum.const]
    rw [cube_length,num_pow_two]
    dsimp only [q,N,H]; grind

end CharacterSumProofs
