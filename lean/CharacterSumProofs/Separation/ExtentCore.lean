import CharacterSumProofs.Finite

namespace CharacterSumProofs.Separation
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

theorem sq_nonneg (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have e : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg e e
    grind

theorem sq_mono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
  have := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a by grind)
  grind

theorem le_of_sq_le {a b : R} (hb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b := by
  apply Classical.byContradiction; intro e
  have := OrderedRing.mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
  grind

theorem pow_nn {x : R} (h : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h

theorem pow_mono_exp {x : R} (hx : 1 ≤ x) {k m : Nat} (h : k ≤ m) : x^k ≤ x^m := by
  induction h with
  | refl => grind
  | @step m h ih =>
    have := OrderedRing.mul_le_mul_of_nonneg_left hx (pow_nn (show 0 ≤ x by grind) m)
    rw [Semiring.pow_succ]; grind

theorem sum_mono {α : Type} (xs : List α) (f g : α → R)
    (h : ∀ a ∈ xs, f a ≤ g a) : sumL xs f ≤ sumL xs g := by
  induction xs with
  | nil => simp [sumL]
  | cons a xs ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hh := h a List.mem_cons_self
    simp only [sumL]; grind

theorem sum_nonneg {α : Type} (xs : List α) (f : α → R) (h : ∀ a ∈ xs, 0 ≤ f a) :
    0 ≤ sumL xs f := by
  have := sum_mono xs (fun _ => 0) f h
  simpa only [Sum.const, Semiring.mul_zero] using this

/-- Lagrange's identity by adjoining one coordinate. -/
theorem dot_cauchy {α : Type} (xs : List α) (f g : α → R) :
    sumL xs (fun x => f x*g x) * sumL xs (fun x => f x*g x) ≤
      sumL xs (fun x => f x*f x) * sumL xs (fun x => g x*g x) := by
  induction xs with
  | nil => simp only [sumL]; grind
  | cons a xs ih =>
    have terms (x : α) : 0 ≤ (f a*g x - g a*f x)*(f a*g x - g a*f x) := sq_nonneg _
    have hn := sum_nonneg xs _ (fun x _ => terms x)
    have ident : (fun x => (f a*g x - g a*f x)*(f a*g x - g a*f x)) =
        fun x => f a*f a*(g x*g x) + g a*g a*(f x*f x) + (-(2*f a*g a))*(f x*g x) := by
      funext x; grind
    rw [ident, Sum.add, Sum.add, Sum.mul, Sum.mul, Sum.mul] at hn
    simp only [sumL]; grind

def normSq (z : R × R) := z.1*z.1+z.2*z.2

def cmul (b a : R × R) := (b.1*a.1-b.2*a.2, b.1*a.2+b.2*a.1)

def complexSum {J : Type} (js : List J) (z : J → R × R) : R × R :=
  (sumL js (fun j => (z j).1),sumL js (fun j => (z j).2))

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem normSq_mul (z w : R × R) : normSq (cmul z w)=normSq z*normSq w := by
  simp only [normSq,cmul]; grind

theorem normSq_nonneg (z : R × R) : 0 ≤ normSq z := by
  have := sq_nonneg z.1; have := sq_nonneg z.2; unfold normSq; grind

theorem complex_triangle_sq (z w : R × R) (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : normSq z ≤ a*a) (hw : normSq w ≤ b*b) :
    normSq (z.1+w.1,z.2+w.2) ≤ (a+b)*(a+b) := by
  have t := sq_nonneg (z.1*w.2-z.2*w.1)
  have p := OrderedRing.mul_le_mul_of_nonneg_right hz (normSq_nonneg w)
  have q := OrderedRing.mul_le_mul_of_nonneg_left hw (sq_nonneg a)
  have cross : z.1*w.1+z.2*w.2 ≤ a*b := by
    apply le_of_sq_le (OrderedRing.mul_nonneg ha hb)
    dsimp only [normSq] at *; grind
  dsimp only [normSq] at *; grind

theorem complex_sum_bound {J : Type} (js : List J) (z : J → R × R) (radius : J → R)
    (nn : ∀ j∈js, 0 ≤ radius j) (bounds : ∀ j∈js, normSq (z j) ≤ radius j*radius j) :
    normSq (complexSum js z) ≤ sumL js radius * sumL js radius := by
  induction js with
  | nil => dsimp [complexSum,normSq,sumL]; grind
  | cons j js ih =>
    have h := fun x (hx : x∈js) => List.mem_cons_of_mem j hx
    exact complex_triangle_sq (z j) (complexSum js z) (radius j) (sumL js radius)
      (nn _ List.mem_cons_self) (sum_nonneg _ _ (fun x hx => nn x (h x hx)))
      (bounds _ List.mem_cons_self) (ih (fun x hx => nn x (h x hx)) (fun x hx => bounds x (h x hx)))

theorem real_target_real_stabilizer (u v : R) :
    u*u+v*v ≤ (u+v)*(u+v) ∨ u*u+v*v ≤ (u-v)*(u-v) := by
  by_cases h : 0 ≤ u*v
  · left; grind
  · right; grind

theorem affine_extension_bound {f M scale : R} (hf : 0 ≤ f) (hm : 0 ≤ M)
    (cap : scale*f ≤ 1) (ext : f ≤ scale*(M*M)) : f ≤ M := by
  have := OrderedRing.mul_le_mul_of_nonneg_left ext hf
  have := OrderedRing.mul_le_mul_of_nonneg_right cap (sq_nonneg M)
  apply le_of_sq_le hm; grind

/-- Real coordinates include realifications of complex vectors. Absorb the
coefficient phases into the unit atoms, so that their weights are nonnegative. -/
private theorem approx_l1_with_root {ι J : Type} (coords : List ι) (terms : List J)
    (ψ : ι → R) (φ : J → ι → R) (w : J → R) (δ q : R)
    (hw : ∀ j ∈ terms, 0 ≤ w j) (hq : 0 ≤ q) (hd : 0 ≤ δ) (hlt : δ < 1)
    (norm : sumL coords (fun i => ψ i*ψ i) = 1)
    (overlap : ∀ j ∈ terms, let u := sumL coords (fun i => ψ i*φ j i); u*u ≤ q*q)
    (err : let e := fun i => ψ i - sumL terms (fun j => w j*φ j i)
           sumL coords (fun i => e i*e i) ≤ δ*δ) :
    (1-δ)*(1-δ) ≤ q*q*(sumL terms w * sumL terms w) := by
  let e := fun i => ψ i - sumL terms (fun j => w j*φ j i)
  let u := fun j => sumL coords (fun i => ψ i*φ j i)
  have cs := dot_cauchy coords ψ e
  rw [norm, Semiring.one_mul] at cs
  have he := le_of_sq_le hd (Std.IsPreorder.le_trans _ _ _ cs err)
  have splitSum : sumL coords (fun i => ψ i*e i) + sumL terms (fun j => w j*u j) = 1 := by
    unfold u
    simp only [← Sum.mul]
    rw [Sum.swap terms coords, ← Sum.add, ← norm]
    apply Sum.congr; intro i
    dsimp [e]
    have h (j) : w j*(ψ i*φ j i) = ψ i*(w j*φ j i) := by grind
    simp only [h, Sum.mul]; grind
  have bound := sum_mono terms (fun j => w j*u j) (fun j => q*w j) (by
    intro j hj
    have b := OrderedRing.mul_le_mul_of_nonneg_left (le_of_sq_le hq (overlap j hj)) (hw j hj)
    grind)
  rw [Sum.mul] at bound
  have := sq_mono (show 0 ≤ 1-δ by grind) (show 1-δ ≤ q*sumL terms w by grind)
  grind

private theorem finite_radius {J : Type} (js : List J) (u : J → R) {F : R} (hf : 0 ≤ F)
    (bounds : ∀ j∈js, u j*u j ≤ F) :
    ∃ q : R, 0 ≤ q ∧ q*q ≤ F ∧ ∀ j∈js, u j*u j ≤ q*q := by
  classical
  induction js with
  | nil => exact ⟨0,by grind,by grind,by simp⟩
  | cons j js ih =>
    obtain ⟨q,nn,cap,tail⟩ := ih (fun x hx => bounds x (List.mem_cons_of_mem _ hx))
    by_cases old : u j*u j ≤ q*q
    · exact ⟨q,nn,cap,fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ old) (tail x)⟩
    · have head := bounds j List.mem_cons_self
      let a := if 0 ≤ u j then u j else -u j
      have good : 0 ≤ a ∧ a*a=u j*u j := by dsimp [a]; split <;> constructor <;> grind
      refine ⟨a,good.1,by rw [good.2]; exact head,fun x hx => ?_⟩
      rw [good.2]; rcases List.mem_cons.mp hx with eq|hx
      · rw [eq]; grind
      · have := tail x hx; grind

/-- Finite overlap bounds need no square root operation in the scalar ring. -/
theorem approx_l1_lower_bound {ι J : Type} (coords : List ι) (terms : List J)
    (ψ : ι → R) (φ : J → ι → R) (w : J → R) (δ F : R)
    (hw : ∀ j ∈ terms, 0 ≤ w j) (hf : 0 ≤ F) (hd : 0 ≤ δ) (hlt : δ < 1)
    (norm : sumL coords (fun i => ψ i*ψ i) = 1)
    (overlap : ∀ j ∈ terms, let u := sumL coords (fun i => ψ i*φ j i); u*u ≤ F)
    (err : let e := fun i => ψ i - sumL terms (fun j => w j*φ j i)
           sumL coords (fun i => e i*e i) ≤ δ*δ) :
    (1-δ)*(1-δ) ≤ F*(sumL terms w*sumL terms w) := by
  obtain ⟨q,nn,cap,localBound⟩ := finite_radius terms (fun j => sumL coords (fun i => ψ i*φ j i)) hf overlap
  have h := approx_l1_with_root coords terms ψ φ w δ q hw nn hd hlt norm localBound err
  exact Std.IsPreorder.le_trans _ _ _ h (OrderedRing.mul_le_mul_of_nonneg_right cap (sq_nonneg _))

theorem extent_ge_inv_fidelity {ι J : Type} (coords : List ι) (terms : List J)
    (ψ : ι → R) (φ : J → ι → R) (w : J → R) (F : R)
    (hw : ∀ j ∈ terms, 0 ≤ w j) (hf : 0 ≤ F)
    (norm : sumL coords (fun i => ψ i*ψ i) = 1)
    (overlap : ∀ j ∈ terms, let u := sumL coords (fun i => ψ i*φ j i); u*u ≤ F)
    (decomp : ∀ i, ψ i = sumL terms (fun j => w j*φ j i)) :
    1 ≤ F*(sumL terms w * sumL terms w) := by
  have h := approx_l1_lower_bound coords terms ψ φ w 0 F hw hf (by grind) (by grind)
    norm overlap (by simp only [← decomp, AddCommGroup.sub_self, Sum.const,
      Semiring.mul_zero]; grind)
  grind

omit [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
/-- Apply the averaged Clifford operators to an attaining atom. After a
global phase choice its overlap is q. Each orbit coefficient is 1/(|G|q). -/
theorem clifford_derivative_extent_eq {G ι : Type} (gs : List G) (ψ : ι → R)
    (orbit : G → ι → R) (q c : R) (hc : 0 ≤ c)
    (scale : OfNat.ofNat gs.length * q * c = 1)
    (project : ∀ i, sumL gs (fun g => orbit g i) = OfNat.ofNat gs.length * q * ψ i) :
    (∀ i, sumL gs (fun g => c*orbit g i) = ψ i) ∧
      0 ≤ c ∧ q*q*(sumL gs (fun _ => c)*sumL gs (fun _ => c)) = 1 := by
  refine ⟨fun i => ?_, hc, ?_⟩
  · rw [Sum.mul, project]; grind
  · rw [Sum.const]
    have := congrArg (fun x : R => x*x) scale
    grind

theorem nodup_card_le {α : Type} (xs ys : List α) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x∈ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have mem := sub a List.mem_cons_self
    have bound := ih (ys.erase a) ht (by
      intro x hx
      have ne : x ≠ a := fun h => ha (h ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub x (List.mem_cons_of_mem _ hx)))
    have pos := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at bound; simp; omega

section Cube
variable {A : Type} [CommRing A]

theorem cube_shift_sum {n} (a : Bits n) (f : Bits n → A) :
    sumL (cube n) (fun x => f (bx x a)) = sumL (cube n) f := by
  induction n with
  | zero =>
    have h : bx Fin.elim0 a=Fin.elim0 := funext fun i => i.elim0
    simp [cube,sumL,h]
  | succ n ih =>
    let tail := fun i : Fin n => a i.succ
    have shift (b : Bool) (x : Bits n) : bx (cons b x) a = cons (b ^^ a 0) (bx x tail) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [Sum.cube_succ,Sum.cube_succ]
    simp only [shift]
    rw [ih tail (fun x => f (cons (false ^^ a 0) x)),ih tail (fun x => f (cons (true ^^ a 0) x))]
    cases a 0 <;> simp <;> grind

theorem cast_two_pow (n : Nat) : OfNat.ofNat (α := A) (2^n) = (2:A)^n := by
  induction n with
  | zero => rw [Nat.pow_zero,Semiring.pow_zero]
  | succ n ih => rw [Nat.pow_succ,Semiring.ofNat_mul,Semiring.pow_succ,ih]
end Cube

/-- Acting on an arbitrary atom, the average of D X^a D* evaluates the
rank-one projector in the flat-phase basis. Both sides omit 2^(-n). -/
theorem derivative_operator_average {n} (P atom : Bits n → C8) (x : Bits n) :
    sumL (cube n) (fun a => P x * (C8.conj (P (bx a x))*atom (bx a x))) =
      P x * sumL (cube n) (fun y => C8.conj (P y)*atom y) := by
  rw [Sum.mul,cube_shift_sum x (fun y => C8.conj (P y)*atom y)]

theorem term_le_sum {α : Type} (xs : List α) (f : α → R) (nn : ∀ x∈xs, 0 ≤ f x)
    {x : α} (mem : x∈xs) : f x ≤ sumL xs f := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    have ht := fun y (hy : y∈xs) => nn y (List.mem_cons_of_mem a hy)
    have ha := nn a List.mem_cons_self
    rcases List.mem_cons.mp mem with eq|hx
    · rw [eq,sumL]; have := sum_nonneg xs f ht; grind
    · have := ih ht hx; rw [sumL]; grind

/-- A pure projector twirl has unit fidelity at the identity branch. Evaluate
the twirl in the target and use positivity of every fidelity deficit. -/
theorem pure_projector_twirl {J : Type} (js : List J) (idBranch : J) (mem : idBranch∈js)
    (fidelity : J → R) (cap : ∀ j∈js, fidelity j ≤ 1)
    (twirl : sumL js fidelity = OfNat.ofNat js.length) : fidelity idBranch = 1 := by
  let deficit := fun j => 1-fidelity j
  have nonneg (j) (hj : j∈js) : 0 ≤ deficit j := by have := cap j hj; dsimp [deficit]; grind
  have total : sumL js deficit = 0 := by
    have eq : deficit = fun j => 1 + (-1)*fidelity j := by funext j; dsimp [deficit]; grind
    rw [eq,Sum.add,Sum.const,Sum.mul,twirl]; grind
  have b := term_le_sum js deficit nonneg mem
  rw [total] at b; have := cap idBranch mem; dsimp [deficit] at b; grind


/-- For the projector twirl, choose the global phase of the identity atom
so its overlap is nonnegative. The target equals that atom; its unit
coefficient is an optimal decomposition. -/
theorem projector_twirl_decomposition {G I : Type} (gs : List G) (coords : List I)
    (identity : G) (mem : identity∈gs) (ψ : I → R) (orbit : G → I → R)
    (norm : sumL coords (fun i => ψ i*ψ i)=1)
    (units : ∀ g∈gs, sumL coords (fun i => orbit g i*orbit g i)=1)
    (positive : 0 ≤ sumL coords (fun i => ψ i*orbit identity i))
    (twirl : sumL gs (fun g => let z := sumL coords (fun i => ψ i*orbit g i); z*z) =
      OfNat.ofNat gs.length) :
    sumL coords (fun i => ψ i*orbit identity i)=1 ∧ ∀ i∈coords, ψ i=orbit identity i := by
  let z := fun g => sumL coords (fun i => ψ i*orbit g i)
  have top := pure_projector_twirl gs identity mem (fun g => z g*z g) (by
    intro g hg; have h := dot_cauchy coords ψ (orbit g); rw [norm,units g hg,Semiring.one_mul] at h; exact h) twirl
  have lo := le_of_sq_le positive (show 1*1 ≤ z identity*z identity by rw [top]; grind)
  have hi := le_of_sq_le (show (0:R) ≤ 1 by grind) (show z identity*z identity ≤ 1*1 by rw [top]; grind)
  have value : z identity=1 := by grind
  refine ⟨value,fun i hi => ?_⟩
  let delta := fun i => (ψ i-orbit identity i)*(ψ i-orbit identity i)
  have split : delta = fun i => ψ i*ψ i+orbit identity i*orbit identity i+(-2)*(ψ i*orbit identity i) := by
    funext i; dsimp [delta]; grind
  have zero : sumL coords delta=0 := by
    rw [split,Sum.add,Sum.add,Sum.mul,norm,units identity mem]
    change 1+1+-2*z identity=0; rw [value]; grind
  have h := term_le_sum coords delta (fun _ _ => sq_nonneg _) hi
  rw [zero] at h
  have eq := le_of_sq_le (show (0:R) ≤ 0 by grind) (show (ψ i-orbit identity i)*(ψ i-orbit identity i) ≤ 0*0 by
    dsimp only [delta] at h; grind)
  have neg := le_of_sq_le (show (0:R) ≤ 0 by grind) (show (orbit identity i-ψ i)*(orbit identity i-ψ i) ≤ 0*0 by
    dsimp only [delta] at h; grind)
  grind

/-- Construct the attaining decomposition from the applied projector
identity. The orbit consists of stabilizer rays in the chosen dictionary. -/
theorem derivative_decomposition {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [OrderedRing K] {G ι : Type} (gs : List G) (ψ : ι → K)
    (orbit : G → ι → K) (stabilizer : (ι → K) → Prop) (atoms : ∀ g∈gs, stabilizer (orbit g))
    (q : K) (hq : 0 < q) (order : 0 < OfNat.ofNat (α := K) gs.length)
    (project : ∀ i, sumL gs (fun g => orbit g i)=OfNat.ofNat gs.length*q*ψ i) :
    ∃ c : K, 0 ≤ c ∧ (∀ g∈gs, stabilizer (orbit g)) ∧
      (∀ i, sumL gs (fun g => c*orbit g i) = ψ i) ∧
      q*q*(sumL gs (fun _ => c)*sumL gs (fun _ => c))=1 := by
  let m := OfNat.ofNat (α := K) gs.length*q
  have mp : 0 < m := OrderedRing.mul_pos order hq
  have eq : m*m⁻¹=1 := Field.mul_inv_cancel (by grind)
  have nn : 0 ≤ m⁻¹ := by
    apply Classical.byContradiction; intro e
    have := OrderedRing.mul_lt_mul_of_pos_left (show m⁻¹ < 0 by grind) mp
    grind
  obtain ⟨dec,_,cost⟩ := clifford_derivative_extent_eq gs ψ orbit q m⁻¹ nn eq project
  exact ⟨_,nn,atoms,dec,cost⟩

end CharacterSumProofs.Separation
