import CharacterSumProofs.CyclicCarry

namespace CharacterSumProofs.Welch

abbrev Point := Nat × Nat

def bulkAlphabet : List Point := [(6,2), (2,0), (1,6), (0,2)]

def seamAlphabet : List Point := bulkAlphabet ++ [(3,1), (1,0)]

def emitted : List Point → Point
  | [] => (0,0)
  | v :: vs => let s := emitted vs; (v.1+s.1, v.2+s.2)

/-- Nonnegative depths, indexed from (1,1). The potential is their negative. -/
private def rows : Array (Array Nat) := #[
  #[4,4,3,4,4,3,2,1,1,1,1,1],
  #[4,3,4,3,3,2,2,2,1,2,2,1],
  #[3,3,3,3,3,2,2,1,2,1,1,1],
  #[2,3,3,2,3,3,2,1,1,1,1,1],
  #[2,3,2,3,2,2,1,1,1,1,1,1],
  #[2,2,2,2,2,2,1,1,1,1,1,1],
  #[1,1,2,2,1,2,2,1,1,1,1,1],
  #[1,1,2,1,2,1,1,1,1,1,1,1],
  #[1,1,1,1,1,1,1,1,1,1,1,1],
  #[1,1,1,1,1,1,1,1,1,1,1,1],
  #[1,1,1,1,1,1,1,1,1,1,1,1],
  #[1,1,1,1,1,1,1,1,1,1,1,1]]

private def depth : Nat → Nat → Nat
  | x+1, y+1 => (rows.getD x #[]).getD y 0
  | _, _ => 0

def potential (q : Point) : Int := -(depth q.1 q.2 : Int)

def InBox (q : Point) : Prop := 1 ≤ q.1 ∧ q.1 ≤ 25 ∧ 1 ≤ q.2 ∧ q.2 ≤ 25

/-- A bulk edge chooses an arbitrary list of at most six alphabet letters. -/
structure BulkEdge (q r : Point) (k : Nat) : Prop where
  source : InBox q
  target : InBox r
  cap : k ≤ 6
  emission : ∃ w : List Point, w.length = k ∧ (∀ v ∈ w, v ∈ bulkAlphabet) ∧
    q.1 + (emitted w).1 = 2*r.1 ∧ q.2 + (emitted w).2 = 2*r.2

private def emissions : Nat → List Point
  | 0 => [(0,0)]
  | k+1 => (emissions k).flatMap fun s => bulkAlphabet.map fun v => (v.1+s.1,v.2+s.2)

private theorem mem_emissions (w : List Point) (valid : ∀ v ∈ w, v ∈ bulkAlphabet) :
    emitted w ∈ emissions w.length := by
  induction w with
  | nil => simp [emissions, emitted]
  | cons v vs ih =>
    have head := valid v (by simp)
    have tail := ih (fun a ha => valid a (by simp [ha]))
    exact List.mem_flatMap.mpr ⟨_, tail, List.mem_map.mpr ⟨v, head, rfl⟩⟩

private theorem depth_le_four {x y : Nat} (hx : 1 ≤ x ∧ x ≤ 25) (hy : 1 ≤ y ∧ y ≤ 25) :
    depth x y ≤ 4 := by
  have tab : ∀ i j : Fin 25, depth (i.val+1) (j.val+1) ≤ 4 := by decide
  simpa [Nat.sub_add_cancel hx.1, Nat.sub_add_cancel hy.1] using
    tab ⟨x-1, by omega⟩ ⟨y-1, by omega⟩

theorem potential_range {q : Point} (box : InBox q) :
    -4 ≤ potential q ∧ potential q ≤ 0 := by
  obtain ⟨a,b,c,d⟩ := box
  have := depth_le_four ⟨a,b⟩ ⟨c,d⟩
  unfold potential
  omega

/-- Five or more letters pay for the entire potential range. For the four
remaining positive degrees and the zero degree, test the actual emissions.
A source of depth less than the degree already satisfies the inequality. -/
private def testSource (x y k : Nat) : Bool :=
  depth x y < k || (emissions k).all fun s =>
    let X := x+s.1
    let Y := y+s.2
    X%2 != 0 || Y%2 != 0 || 50 < X || 50 < Y ||
      depth x y + 1 ≤ k + depth (X/2) (Y/2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificate : ∀ k : Fin 5, ∀ i j : Fin 25,
    testSource (i.val+1) (j.val+1) k.val = true := by decide

theorem bulk_potential {q r : Point} {k : Nat} (edge : BulkEdge q r k) :
    0 ≤ (k : Int) - 1 + potential q - potential r := by
  obtain ⟨box,box',_,w,rfl,valid,ex,ey⟩ := edge
  have ⟨lo,hi⟩ := potential_range box
  have ⟨lo',hi'⟩ := potential_range box'
  by_cases large : 5 ≤ w.length
  · omega
  obtain ⟨a,b,c,d⟩ := box
  obtain ⟨_,bx,_,by'⟩ := box'
  have ok := certificate ⟨w.length, by omega⟩ ⟨q.1-1, by omega⟩ ⟨q.2-1, by omega⟩
  simp only [Nat.sub_add_cancel a, Nat.sub_add_cancel c, testSource, Bool.or_eq_true,
    decide_eq_true_eq] at ok
  unfold potential
  rcases ok with paid | tests
  · omega
  have test := List.all_eq_true.mp tests _ (mem_emissions w valid)
  simp [ex, ey] at test
  omega

/-- Degree accumulated before slot i. -/
def used (k : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => used k i + k i

/-- Telescoping from any layer of a bulk walk. -/
theorem walk_potential (q : Nat → Point) (k : Nat → Nat) (s m : Nat)
    (edges : ∀ i, s ≤ i → i < s+m → BulkEdge (q i) (q (i+1)) (k i)) :
    (m : Int) ≤ (used k (s+m) : Int) - used k s + potential (q s) - potential (q (s+m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun i lo hi => edges i lo (by omega))
    have last := bulk_potential (edges (s+m) (by omega) (by omega))
    change (m : Int) + 1 ≤ ((used k (s+m) + k (s+m) : Nat) : Int) - used k s +
      potential (q s) - potential (q (s+m+1))
    rw [Int.natCast_add]
    omega

theorem bulk_walk_degree (q : Nat → Point) (k : Nat → Nat) (s m : Nat)
    (edges : ∀ i, s ≤ i → i < s+m → BulkEdge (q i) (q (i+1)) (k i)) :
    m + used k s ≤ used k (s+m) + 4 := by
  cases m with
  | zero => simp
  | succ m =>
    have first := potential_range (edges s (by omega) (by omega)).source
    have last := potential_range (edges (s+m) (by omega) (by omega)).target
    have walk := walk_potential q k s (m+1) edges
    rw [show s+(m+1) = s+m+1 by omega] at walk ⊢
    omega

/-- Split just after the seam and at the requested layer. -/
theorem degree_offset_window (q : Nat → Point) (k : Nat → Nat) {h i J : Nat}
    (lo : 1 ≤ i) (hi : i ≤ h) (budget : used k h ≤ J)
    (bulk : ∀ j, 1 ≤ j → j < h → BulkEdge (q j) (q (j+1)) (k j)) :
    (i : Int)-5 ≤ used k i ∧ (used k i : Int) ≤ i+((J : Int)-h)+4 := by
  have pre := bulk_walk_degree q k 1 (i-1) (fun j a b => bulk j a (by omega))
  have post := bulk_walk_degree q k i (h-i) (fun j a b => bulk j (by omega) (by omega))
  rw [show 1+(i-1) = i by omega] at pre
  rw [show i+(h-i) = h by omega] at post
  omega

private theorem weighted_nonnegative {h : Nat} (e : Fin h → Nat) :
    0 ≤ Carry.weighted (fun i => (e i : Int)) ∧
    ∀ i, 0 < e i → 0 < Carry.weighted (fun j => (e j : Int)) := by
  induction h with
  | zero => exact ⟨Int.le_refl 0, fun i => Fin.elim0 i⟩
  | succ h ih =>
    obtain ⟨lo,pos⟩ := ih (fun i => e i.succ)
    simp only [Carry.weighted]
    refine ⟨by omega, fun i => ?_⟩
    refine Fin.cases (by omega) (fun j hj => ?_) i
    have := pos j hj
    omega

/-- An integer carry path with the twisted endpoints and a nonzero,
nonnegative emission has strictly positive coordinates at every layer. -/
theorem positive_carries {h : Nat} (a b : Fin h → Nat) (x y : Fin (h+1) → Int)
    (sx : Carry.Steps (fun i => (a i : Int)) x) (sy : Carry.Steps (fun i => (b i : Int)) y)
    (tx : x (Fin.last h) = y 0) (ty : y (Fin.last h) = 2*x 0)
    (live : ∃ i, 0 < a i ∨ 0 < b i) : ∀ i, 0 < x i ∧ 0 < y i := by
  let B := (2 : Int)^h
  let A := Carry.weighted (fun i => (a i : Int))
  let C := Carry.weighted (fun i => (b i : Int))
  have hx : x 0 + A = B * y 0 := (Carry.telescope _ _ _).mp ⟨x,rfl,tx,sx⟩
  have hy : y 0 + C = B * (2*x 0) := (Carry.telescope _ _ _).mp ⟨y,rfl,ty,sy⟩
  have combine : A+B*C = (2*B*B-1)*x 0 := by grind
  have ⟨a0,ap⟩ := weighted_nonnegative a
  have ⟨c0,cp⟩ := weighted_nonnegative b
  change 0 ≤ A at a0
  change 0 ≤ C at c0
  have radix : 0 < B := Int.pow_pos (by decide)
  have num : 0 < A+B*C := by
    obtain ⟨i,ha | hb⟩ := live
    · have hp : 0 < A := ap i ha
      have := Int.mul_nonneg (Int.le_of_lt radix) c0
      omega
    · have hp : 0 < C := cp i hb
      have := Int.mul_pos radix hp
      omega
  rw [combine] at num
  have coeff : 0 < 2*B*B-1 := by
    have := Int.mul_pos radix radix
    grind
  have x0 := Int.pos_of_mul_pos_right num coeff
  have y0 := Int.pos_of_mul_pos_right (show 0 < B*y 0 by omega) radix
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨x0,y0⟩
  | succ i ih =>
    have hx := sx i
    have hy := sy i
    dsimp only at hx hy
    omega

/-- Each available letter, including either extra seam letter, has positive
coordinate sum. Consequently every nonempty closing Welch word stays
strictly inside the positive quadrant. -/
theorem nonempty_word_positive {h : Nat} (word : Fin h → List Point)
    (letters : ∀ i v, v ∈ word i → v ∈ seamAlphabet)
    (nonempty : ∃ i, word i ≠ []) (x y : Fin (h+1) → Int)
    (sx : Carry.Steps (fun i => ((emitted (word i)).1 : Int)) x)
    (sy : Carry.Steps (fun i => ((emitted (word i)).2 : Int)) y)
    (tx : x (Fin.last h) = y 0) (ty : y (Fin.last h) = 2*x 0) :
    ∀ i, 0 < x i ∧ 0 < y i := by
  apply positive_carries _ _ x y sx sy tx ty
  obtain ⟨i,ne⟩ := nonempty
  refine ⟨i, ?_⟩
  cases hw : word i with
  | nil => contradiction
  | cons v vs =>
    have hv := letters i v (by simp [hw])
    simp [seamAlphabet, bulkAlphabet] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [emitted] <;> omega

end CharacterSumProofs.Welch
