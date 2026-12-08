import CharacterSumProofs.MultiStrandCarry

/-! Folding a conjugate label, including labels in the final incomplete block. -/

namespace CharacterSumProofs.MultiStrand

private def evalList (B : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + B * evalList B xs

private theorem eval_ofFn {b} (B : Int) (s : Vec b) :
    evalList B (List.ofFn s) = radix B s := by
  induction b with
  | zero => simp [evalList, radix]
  | succ b ih => simp [List.ofFn_succ, evalList, radix, ih]

private theorem eval_append (B : Int) (x y : List Int) :
    evalList B (x ++ y) = evalList B x + B^x.length * evalList B y := by
  induction x with
  | nil => simp [evalList]
  | cons a x ih => simp only [List.cons_append, List.length_cons, evalList, Int.pow_succ, ih]; grind

private theorem eval_scale (B k : Int) (s : List Int) :
    evalList B (s.map (k*·)) = k * evalList B s := by
  induction s with
  | nil => simp [evalList]
  | cons a s ih => simp only [List.map_cons, evalList, ih]; grind

/-- Rotate the last `q` strands to the front. Only the strands which did
not wrap acquire the common seam factor. -/
private def bulk (δ q : Nat) (s : List Int) : List Int :=
  s.drop (s.length-q) ++ (s.take (s.length-q)).map ((2:Int)^δ * ·)

private theorem bulk_difference (B : Int) (δ q : Nat) (s : List Int) (hq : q ≤ s.length) :
    evalList B (bulk δ q s) - 2^δ * B^q * evalList B s =
      (B^s.length*2^δ-1) * (-evalList B (s.drop (s.length-q))) := by
  let x := s.take (s.length-q)
  let y := s.drop (s.length-q)
  have hx : x.length = s.length-q := List.length_take_of_le (Nat.sub_le ..)
  have hy : y.length = q := by dsimp [y]; rw [List.length_drop]; omega
  have he : evalList B s = evalList B x + B^(s.length-q)*evalList B y := by
    rw [← hx, ← eval_append, List.take_append_drop]
  have hp : B^s.length = B^q * B^(s.length-q) := by rw [← Int.pow_add, Nat.add_sub_of_le hq]
  change evalList B (y ++ x.map ((2:Int)^δ * ·)) - _ = _ * (-evalList B y)
  rw [eval_append, eval_scale, hy, he, hp]
  grind

private def digits (h δ l : Nat) (s : List Int) : List Int :=
  if l < s.length*h then bulk δ (l/h) s else s.map ((2:Int)^(l-s.length*h) * ·)

private theorem digits_length (h δ l : Nat) (s : List Int) :
    (digits h δ l s).length = s.length := by
  unfold digits
  split
  · simp [bulk]
  · simp

/-- Time slot of a label with scalar exponent index `l`. -/
def foldedSlot (b h l : Nat) : Nat := if l < b*h then l%h else 0

theorem foldedSlot_lt (b l : Nat) {h} (hh : 0 < h) : foldedSlot b h l < h := by
  unfold foldedSlot
  split
  · exact Nat.mod_lt _ hh
  · exact hh

/-- Signed vector placed in the selected time slot. -/
def foldedVec {b} (h δ l : Nat) (s : Vec b) : Vec b := fun j =>
  (digits h δ l (List.ofFn s))[j.val]'(by rw [digits_length, List.length_ofFn]; exact j.isLt)

private theorem folded_eval {b} (h δ l : Nat) (s : Vec b) :
    radix ((2:Int)^h) (foldedVec h δ l s) = evalList (2^h) (digits h δ l (List.ofFn s)) := by
  rw [← eval_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [digits_length]
  · intro i hi hi'
    simp [List.getElem_ofFn, foldedVec]

/-- The exact exponent congruence, for arbitrary signed stencils and both
bulk and seam labels. The statement even holds for indices beyond one period. -/
theorem folded_congruence {b h} (hh : 0 < h) (δ l : Nat) (s : Vec b) (d : Int)
    (hd : radix (2^h) s % (2^(b*h+δ)-1) = d % (2^(b*h+δ)-1)) :
    (2^foldedSlot b h l * radix (2^h) (foldedVec h δ l s)) % (2^(b*h+δ)-1) =
      (2^(l+δ)*d) % (2^(b*h+δ)-1) := by
  let M : Int := 2^(b*h+δ)-1
  let source := List.ofFn s
  have len : source.length = b := List.length_ofFn
  have ev := eval_ofFn ((2:Int)^h) s
  change evalList _ source = _ at ev
  have equiv : (2^foldedSlot b h l * radix (2^h) (foldedVec h δ l s)) % M =
      (2^(l+δ)*radix (2^h) s) % M := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    rw [folded_eval, ← ev]
    change M ∣ 2^foldedSlot b h l * evalList (2^h) (digits h δ l source) - _
    by_cases hl : l < b*h
    · have hq : l/h < b := (Nat.div_lt_iff_lt_mul hh).mpr hl
      have eqn := bulk_difference ((2:Int)^h) δ (l/h) source (by omega)
      rw [len] at eqn
      have hM : M = ((2:Int)^h)^b*2^δ-1 := by
        dsimp [M]; rw [Int.pow_add, ← Int.pow_mul, Nat.mul_comm b h]
      rw [← hM] at eqn
      have hp : (2:Int)^(l+δ) = 2^(l%h) * ((2^h)^(l/h)) * 2^δ := by
        rw [← Int.pow_mul, ← Int.pow_add, ← Int.pow_add, Nat.mod_add_div]
      simp only [foldedSlot, digits, len, hl, if_true, hp]
      exact ⟨2^(l%h)*(-evalList (2^h) (source.drop (b-l/h))), by grind⟩
    · have hp : (2:Int)^(l+δ) = 2^(b*h+δ)*2^(l-b*h) := by
        rw [← Int.pow_add]; congr 1; omega
      simp only [foldedSlot, digits, len, hl, if_false, Int.pow_zero, Int.one_mul, eval_scale, hp]
      exact ⟨-(2^(l-b*h)*evalList (2^h) source), by dsimp [M]; grind⟩
  apply equiv.trans
  change _ % M = _ % M
  rw [Int.mul_emod, Int.mul_emod (2^(l+δ)) d, show radix (2^h) s % M = d % M from hd]

/-- Each family has a nonlinear stencil and the linear stencil for exponent one. -/
inductive Family where | welch | niho1 | niho2

namespace Family

def extra : Family → Nat | .welch => 1 | .niho1 | .niho2 => 3

def delta : Family → Nat | .welch | .niho1 => 1 | .niho2 => 3

def stencil (F : Family) (nonlinear : Bool) : Vec (F.extra+1) :=
  match F, nonlinear with
  | .welch, true => [3,1].get
  | .niho1, true => [-1,1,1,0].get
  | .niho2, true => [-1,0,2,4].get
  | .welch, false => [1,0].get
  | .niho1, false | .niho2, false => [1,0,0,0].get

def exponent (F : Family) (h : Nat) (nonlinear : Bool) : Int :=
  if nonlinear then match F with
    | .welch => 2^h + 3
    | .niho1 => 2^(2*h) + 2^h - 1
    | .niho2 => 2^(3*h+2) + 2^(2*h+1) - 1
  else 1

theorem stencil_radix (F : Family) (h : Nat) (nonlinear : Bool) :
    radix (2^h) (F.stencil nonlinear) = F.exponent h nonlinear := by
  cases F <;> cases nonlinear <;>
    simp [stencil, extra, exponent, radix, Nat.mul_comm _ h, Int.pow_mul,
      Int.pow_succ] <;> grind

theorem label_congruence (F : Family) {h} (hh : 0 < h) (l : Nat) (nonlinear : Bool) :
    let s := F.stencil nonlinear
    let M : Int := 2^((F.extra+1)*h+F.delta)-1
    (2^foldedSlot (F.extra+1) h l * radix (2^h) (foldedVec h F.delta l s)) % M =
      (2^(l+F.delta)*F.exponent h nonlinear) % M :=
  folded_congruence hh _ _ _ _ (by rw [stencil_radix])

/-- Complete closure certificate for each of the three seam shapes. -/
theorem carry_certificate (F : Family) {h K} (hh : 0 < h) (e : Fin h → Vec (F.extra+1))
    (he : ∀ i, l1 (e i) ≤ K) :
    (2^((F.extra+1)*h+F.delta)-1 : Int) ∣ radix (2^h) (emitted e) ↔
      ∃ c, Path F.delta e c ∧ (∀ i, l1 (c i) ≤ K) ∧ ∀ c', Path F.delta e c' → c' = c := by
  rw [closure_iff]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨c,_,hc⟩ := (seam_iff_path e a).mp ha
    exact ⟨c,hc,carry_box hh hc he, fun _ hc' => path_unique hh hc' hc⟩
  · rintro ⟨c,hc,_,_⟩
    exact ⟨c 0,(seam_iff_path _ _).mpr ⟨c,rfl,hc⟩⟩

end Family
end CharacterSumProofs.MultiStrand
