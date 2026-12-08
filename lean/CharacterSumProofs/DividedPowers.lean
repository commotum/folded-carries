import CharacterSumProofs.KasamiAndField

/-! Binary factorial valuations and cyclic merging of conjugate exponents. -/
namespace CharacterSumProofs.DividedPowers

def factorial : Nat → Nat
  | 0 => 1
  | m+1 => (m+1) * factorial m

/-- Finite 2-adic valuation (the value at zero is a convention). -/
def v₂ (m : Nat) : Nat :=
  if m = 0 ∨ m % 2 = 1 then 0 else 1 + v₂ (m / 2)
termination_by m

theorem v₂_exact (e u : Nat) (hu : u % 2 = 1) : v₂ (2^e*u) = e := by
  induction e with
  | zero => simp [v₂, hu]
  | succ e ih =>
    have hpos : 0 < 2^e*u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [Nat.pow_succ, Nat.mul_right_comm, v₂]
    simp [show 2^e*u*2 ≠ 0 by omega, ih, Nat.add_comm]

theorem factorial_pos (m : Nat) : 0 < factorial m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (by omega) ih

private theorem pairs (m : Nat) : ∃ u, u%2=1 ∧ factorial (2*m) = 2^m*factorial m*u := by
  induction m with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨(2*m+1)*u, by simp [Nat.mul_mod,hu], ?_⟩
    rw [show 2*(m+1) = 2*m+1+1 by omega, factorial, factorial, he, Nat.pow_succ, factorial]
    grind

private theorem split_factorial (m : Nat) :
    ∃ u, u%2=1 ∧ factorial m = 2^(m/2)*factorial (m/2)*u := by
  obtain ⟨u, hu, he⟩ := pairs (m/2)
  rcases (show m=2*(m/2) ∨ m=2*(m/2)+1 by omega) with h|h
  · refine ⟨u,hu,?_⟩
    conv => lhs; rw [h]
    exact he
  · refine ⟨m*u, by simp [Nat.mul_mod, hu, show m%2=1 by omega], ?_⟩
    calc
      factorial m = m * factorial (2*(m/2)) := by
        conv => lhs; rw [h, factorial]
        rw [← h]
      _ = _ := by rw [he]; ac_rfl

private theorem factorial_bits (m : Nat) :
    ∃ e u, u%2=1 ∧ factorial m=2^e*u ∧ bitWeight m+e=m := by
  by_cases h : m=0
  · subst m; exact ⟨0,1,rfl,rfl,by rw [bitWeight]; decide⟩
  · obtain ⟨e,v,hv,he,hw⟩ := factorial_bits (m/2)
    obtain ⟨u,hu,hm⟩ := split_factorial m
    refine ⟨m/2+e,v*u,by simp [Nat.mul_mod,hv,hu],?_,?_⟩
    · rw [hm,he,Nat.pow_add]; ac_rfl
    · rw [bitWeight,dif_neg h]; omega
termination_by m

/-- Legendre's formula, with valuation applied to the actual factorial. -/
theorem legendre (m : Nat) : v₂ (factorial m) = m - bitWeight m := by
  obtain ⟨e,u,hu,he,hw⟩ := factorial_bits m
  rw [he,v₂_exact _ _ hu]; omega

/-- An odd factor can be cancelled from divisibility by a power of two. -/
private theorem cancel_odd {u x : Int} (odd : u%2=1) (k : Nat)
    (h : (2:Int)^k ∣ u*x) : (2:Int)^k ∣ x := by
  induction k generalizing x with
  | zero => exact Int.one_dvd _
  | succ k ih =>
    obtain ⟨y,hy⟩ := h
    rw [Int.pow_succ] at hy
    have hx : x%2 = 0 := by
      have he := congrArg (fun z => z%2) hy
      change (u*x)%2 = (2^k*2*y)%2 at he
      rw [Int.mul_emod u x,odd,Int.one_mul,Int.emod_emod] at he
      have : 2^k*2*y = 2*(2^k*y) := by grind
      rw [this,Int.mul_emod_right] at he; exact he
    obtain ⟨z,hz⟩ := Int.dvd_iff_emod_eq_zero.mpr hx
    have mid : u*z=2^k*y := by rw [hz] at hy; grind
    obtain ⟨v,hv⟩ := ih (x:=z) ⟨y,mid⟩
    exact ⟨v,by rw [hz,hv,Int.pow_succ]; ac_rfl⟩

/-- Dividing by j! costs at most j bits of absolute precision. -/
theorem cancel_factorial {x : Int} (j k : Nat)
    (h : (2:Int)^(k+j) ∣ (factorial j:Int)*x) : (2:Int)^k ∣ x := by
  obtain ⟨e,u,hu,he,hw⟩ := factorial_bits j
  have odd : (u:Int)%2=1 := by omega
  apply cancel_odd odd k
  obtain ⟨y,hy⟩ := h
  have fj : (factorial j:Int)=(2:Int)^e*u := by exact_mod_cast he
  have exp : k+j=e+(k+(j-e)) := by omega
  rw [fj,exp,Int.pow_add,Int.pow_add,Int.mul_assoc] at hy
  refine ⟨2^(j-e)*y, ?_⟩
  apply Int.eq_of_mul_eq_mul_left (a:=(2:Int)^e) (Int.ne_of_gt (Int.pow_pos (by decide)))
  rw [hy]; ac_rfl

private theorem val_weight (m : Nat) : v₂ (factorial m) + bitWeight m = m := by
  obtain ⟨e,u,hu,he,hw⟩ := factorial_bits m
  rw [he,v₂_exact _ _ hu]; omega

private theorem half_le_val (m : Nat) : m/2 ≤ v₂ (factorial m) := by
  by_cases h : m=0
  · simp [h]
  · have a := val_weight m
    have b := val_weight (m/2)
    rw [bitWeight,dif_neg h] at a; omega

private theorem weight_pos {m : Nat} (h : 0 < m) : 0 < bitWeight m := by
  rw [bitWeight,dif_neg (show m≠0 by omega)]
  by_cases h' : 0 < m/2
  · have := weight_pos h'; omega
  · omega
termination_by m

abbrev Token (α : Type) (n : Nat) := α × Fin n

/-- The next conjugate in the same family, including the last-to-first seam. -/
def next {α n} (a : Token α n) : Token α n :=
  (a.1, ⟨(a.2.val+1)%n, Nat.mod_lt _ (by have := a.2.isLt; omega)⟩)

def exponent {α n} (d : α → Int) (a : Token α n) : Int := 2^a.2.val * d a.1

def modulus (n : Nat) : Int := 2^n-1

def total {α n} (d : α → Int) (xs : List (Token α n)) : Int :=
  (xs.map (exponent d)).sum

private theorem next_exponent {α n} (d : α → Int) (a : Token α n) :
    modulus n ∣ 2*exponent d a - exponent d (next a) := by
  have hi := a.2.isLt
  by_cases h : a.2.val+1 < n
  · simp only [next,exponent,Nat.mod_eq_of_lt h,Int.pow_succ]
    exact ⟨0, by grind⟩
  · have hs : a.2.val+1=n := by omega
    simp only [next,exponent,hs,Nat.mod_self,Int.pow_zero,Int.one_mul]
    exact ⟨d a.1, by have hp := congrArg (fun k => (2:Int)^k) hs; simp only [Int.pow_succ] at hp; unfold modulus; grind⟩

/-- A pair can be merged in any list context; the merged list stays nonempty. -/
theorem cyclic_merge {α n} (d : α → Int) (a : Token α n)
    (left middle right : List (Token α n)) :
    let before := left ++ a :: (middle ++ a :: right)
    let after := left ++ next a :: (middle ++ right)
    (modulus n ∣ total d before ↔ modulus n ∣ total d after) ∧
    after ≠ [] ∧ before.length = after.length+1 := by
  dsimp only
  obtain ⟨u,hu⟩ := next_exponent d a
  simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
    List.length_append,List.length_cons]
  constructor
  · constructor <;> rintro ⟨v,hv⟩
    · exact ⟨v-u, by grind⟩
    · exact ⟨v+u, by grind⟩
  · exact ⟨by intro h; have := congrArg List.length h; simp at this, by omega⟩

/-- Merge marked pairs within one original multiplicity independently of other positions. -/
def compress {α n} (m : Nat) (a : Token α n) : List (Token α n) :=
  if m=0 then [] else List.replicate (m%2) a ++ compress (m/2) (next a)
termination_by m

private theorem compress_length {α n} (m : Nat) (a : Token α n) :
    (compress m a).length = bitWeight m := by
  rw [compress, bitWeight]
  split <;> simp_all [compress_length (m/2)]
termination_by m
decreasing_by omega

private theorem total_replicate {α n} (d : α → Int) (k : Nat) (a : Token α n) :
    total d (List.replicate k a) = (k:Int)*exponent d a := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [List.replicate_succ,total,List.map_cons,List.sum_cons] at *
    rw [ih, Int.natCast_succ]; grind

private theorem compress_exponent {α n} (d : α → Int) (m : Nat) (a : Token α n) :
    modulus n ∣ (m:Int)*exponent d a-total d (compress m a) := by
  rw [compress]
  split
  · rename_i h; simp [h,total]
  · rename_i h
    obtain ⟨s,hs⟩ := next_exponent d a
    obtain ⟨u,hu⟩ := compress_exponent d (m/2) (next a)
    have hm : (m:Int) = ↑(m%2) + 2*(↑(m/2):Int) := by omega
    refine ⟨(↑(m/2):Int)*s + u, ?_⟩
    change _ - ((List.map _ (_ ++ _)).sum) = _
    rw [List.map_append, List.sum_append]
    change _ - (total d (List.replicate _ _) + total d _) = _
    rw [total_replicate,hm]; grind
termination_by m
decreasing_by omega

/-- A sparse multiplicity table. Each row may carry its own signed exponent family. -/
abbrev Table (α : Type) (n : Nat) := List (Token α n × Nat)

def degree {α n} (ms : Table α n) : Nat := (ms.map Prod.snd).sum

def valuation {α n} (ms : Table α n) : Nat := (ms.map fun p => v₂ (factorial p.2)).sum

def weighted {α n} (d : α → Int) (ms : Table α n) : Int :=
  (ms.map fun p => (p.2:Int)*exponent d p.1).sum

def merged {α n} (ms : Table α n) := ms.flatMap fun p => compress p.2 p.1

private theorem merged_degree {α n} (ms : Table α n) :
    (merged ms).length + valuation ms = degree ms := by
  induction ms with
  | nil => rfl
  | cons p ps ih =>
    simp only [merged,List.flatMap_cons,List.length_append,compress_length,
      degree,valuation,List.map_cons,List.sum_cons] at *
    have := val_weight p.2; omega

private theorem merged_pos {α n} (ms : Table α n) (h : 0 < degree ms) :
    0 < (merged ms).length := by
  induction ms with
  | nil => exact False.elim (Nat.lt_irrefl 0 h)
  | cons p ps ih =>
    simp only [merged,List.flatMap_cons,List.length_append,compress_length] at *
    change 0 < p.2 + degree ps at h
    by_cases hp : 0 < p.2
    · have := weight_pos hp; omega
    · have := ih (by omega); omega

private theorem merged_exponent {α n} (d : α → Int) (ms : Table α n) :
    modulus n ∣ weighted d ms-total d (merged ms) := by
  induction ms with
  | nil => exact ⟨0,by simp [weighted,total,merged]⟩
  | cons p ps ih =>
    obtain ⟨s,hs⟩ := compress_exponent d p.2 p.1
    obtain ⟨u,hu⟩ := ih
    refine ⟨s+u, ?_⟩
    simp only [merged,List.flatMap_cons,total,List.map_append,List.sum_append,
      weighted,List.map_cons,List.sum_cons] at *
    grind

def DegreeFloor {α : Type} {n : Nat} (d : α → Int) (D : Nat) : Prop :=
  ∀ xs : List (Token α n), 0 < xs.length → modulus n ∣ total d xs → D ≤ xs.length

/-- After merging the binary groups, the degree floor applies to the surviving tokens. -/
theorem denominator_bound {α n D} (d : α → Int) (floor : DegreeFloor (n:=n) d D)
    (ms : Table α n) (positive : 0 < degree ms) (closes : modulus n ∣ weighted d ms) :
    valuation ms ≤ degree ms - D := by
  obtain ⟨s,hs⟩ := merged_exponent d ms
  obtain ⟨u,hu⟩ := closes
  have h := floor (merged ms) (merged_pos _ positive) ⟨u-s, by grind⟩
  have := merged_degree ms; omega

private theorem val_mem {α n} {p : Token α n × Nat} {ms : Table α n} (h : p ∈ ms) :
    v₂ (factorial p.2) ≤ valuation ms := by
  induction ms with
  | nil => simp at h
  | cons q qs ih =>
    change _ ≤ v₂ (factorial q.2) + valuation qs
    rcases List.mem_cons.mp h with e|e
    · subst q; omega
    · have := ih e; omega

theorem support_binary {α n D} (d : α → Int) (floor : DegreeFloor (n:=n) d D)
    (ms : Table α n) (positive : 0<D) (deg : degree ms=D) (closes : modulus n ∣ weighted d ms) :
    ∀ p ∈ ms, p.2 ≤ 1 := by
  have hv := denominator_bound d floor ms (by omega) closes
  intro p hp; have := val_mem hp; have := half_le_val p.2; omega

private theorem count_repeats {α n} (ms : Table α n) :
    (ms.filter (fun p => p.2 ≥ 2)).length ≤ valuation ms := by
  induction ms with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    change _ ≤ v₂ (factorial p.2) + valuation ps
    rw [List.filter_cons]; split <;> simp_all only [List.length_cons,decide_eq_true_eq]
    all_goals have := half_le_val p.2; omega

theorem signed_multiplicities {α n D} (d : α → Int) (floor : DegreeFloor (n:=n) d D)
    (ms : Table α n) (deg : degree ms=D+1) (closes : modulus n ∣ weighted d ms) :
    (ms.filter (fun p => p.2 ≥ 2)).length ≤ 1 ∧
    ∀ p ∈ ms, p.2 ≤ 1 ∨ p.2 = 2 ∨ p.2 = 3 := by
  have hv := denominator_bound d floor ms (by omega) closes
  constructor
  · have := count_repeats ms; omega
  · intro p hp; have := val_mem hp; have := half_le_val p.2; omega

theorem slack_one_factorials :
    factorial 0 = 1 ∧ factorial 1 = 1 ∧ factorial 2 = 2*1 ∧ factorial 3 = 2*3 ∧
    (3*3)%8=1 := by decide

end CharacterSumProofs.DividedPowers
