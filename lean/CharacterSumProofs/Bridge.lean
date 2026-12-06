import CharacterSumProofs.Finite

namespace CharacterSumProofs.Bridge
open scoped Classical

local macro "xor_normalize" : tactic => `(tactic| simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm])

abbrev V (n : Nat) := Bits n

theorem bx_assoc {n} (x y z : V n) : bx (bx x y) z = bx x (bx y z) := by
  funext i; exact Bool.xor_assoc ..
theorem bx_comm {n} (x y : V n) : bx x y = bx y x := by funext i; exact Bool.xor_comm ..
@[simp] theorem bx_self {n} (x : V n) : bx x x = zeroBits n := by funext i; simp [bx,zeroBits]
@[simp] theorem bx_zero {n} (x : V n) : bx x (zeroBits n) = x := by funext i; simp [bx,zeroBits]

def polar {n} (h : V n → Bool) (x y : V n) := h (bx x y) ^^ h x ^^ h y ^^ h (zeroBits n)
def third {n} (h : V n → Bool) (x y z : V n) :=
  polar h (bx x y) z ^^ polar h x z ^^ polar h y z

def Linear {n} (P : V n → V n) := ∀ x y, P (bx x y) = bx (P x) (P y)
def Row {n} (l : V n → Bool) := ∀ x y, l (bx x y) = (l x ^^ l y)
def Proj {n} (P : V n → V n) := Linear P ∧ ∀ x, P (P x) = P x

private theorem lin_zero {n} {P : V n → V n} (h : Linear P) : P (zeroBits n) = zeroBits n := by
  have := h (zeroBits n) (zeroBits n); simpa only [bx_self] using this

theorem polar_symm {n} (h : V n → Bool) (x y : V n) : polar h x y = polar h y x := by
  simp only [polar, bx_comm x y]; xor_normalize

private theorem polar_add {n} (h g : V n → Bool) (x y) :
    polar (fun t => h t ^^ g t) x y = (polar h x y ^^ polar g x y) := by simp only [polar]; xor_normalize

private theorem polar_pull {n} (h : V n → Bool) {P} (lin : Linear P) (x y) :
    polar (fun t => h (P t)) x y = polar h (P x) (P y) := by simp only [polar, lin _ _, lin_zero lin]

theorem bridge_quadratic {n} (h : V n → Bool) {P} (lin : Linear P)
    (capture : ∀ x y z, third h x y z = third h (P x) (P y) (P z)) (x y z) :
    third (fun t => h t ^^ h (P t)) x y z = false := by
  have e : third (fun t => h t ^^ h (P t)) x y z =
      (third h x y z ^^ third h (P x) (P y) (P z)) := by
    simp only [third, polar_add, polar_pull h lin, lin _ _]; xor_normalize
  rw [e,capture]; simp

/-- Add one independent row by correcting the old projection along a kernel vector. -/
private theorem extend_row {n} {P : V n → V n} (hp : Proj P) (l : V n → Bool) (hl : Row l) :
    ∃ Q, Proj Q ∧ (∀ x, P (Q x)=P x) ∧ (∀ x, l (Q x)=l x) ∧
      ∀ x, P x=zeroBits n → l x=false → Q x=zeroBits n := by
  by_cases ok : ∀ x, l (P x)=l x
  · exact ⟨P,hp,hp.2,ok,fun _ hx _ => hx⟩
  · obtain ⟨w,hw⟩ := Classical.not_forall.mp ok
    let d := bx w (P w)
    have pd : P d=zeroBits n := by simp [d,hp.1 _ _,hp.2]
    have ld : l d=true := by
      simp only [d,hl _ _]; revert hw; cases l w <;> cases l (P w) <;> decide
    let bit := fun x => l x ^^ l (P x)
    let Q := fun x => if bit x then bx (P x) d else P x
    have keep (x) : P (Q x)=P x := by dsimp only [Q]; split <;> simp [hp.1 _ _,hp.2,pd]
    have keepL (x) : l (Q x)=l x := by
      cases hx : l x <;> cases hpx : l (P x) <;> simp [Q,bit,hx,hpx,hl _ _,ld]
    have linQ : Linear Q := by
      intro x y
      have bxy : bit (bx x y) = (bit x ^^ bit y) := by simp only [bit,hl _ _,hp.1 _ _]; xor_normalize
      simp only [Q,bxy,hp.1 _ _]
      cases bit x <;> cases bit y <;> simp only [Bool.false_xor,Bool.true_xor,
        Bool.not_true,Bool.not_false, if_true,if_false,Bool.false_eq_true]
      all_goals funext i; simp [bx, Bool.xor_left_comm, Bool.xor_comm]
    refine ⟨Q,⟨linQ,?_⟩,keep,keepL,?_⟩
    · intro x
      have bq : bit (Q x)=bit x := by simp only [bit, keep, keepL]
      change (if bit (Q x) then bx (P (Q x)) d else P (Q x)) = _
      rw [bq,keep]
    · intro x hx lx
      have lz : l (zeroBits n)=false := by
        have := hl x x; simpa only [bx_self,Bool.xor_self] using this
      simp [Q,bit,hx,lx,lz]

private theorem extend_rows {n} {P : V n → V n} (hp : Proj P) (ls : List (V n → Bool))
    (linear : ∀ l ∈ ls, Row l) :
    ∃ Q, Proj Q ∧ (∀ x, P (Q x)=P x) ∧ (∀ l ∈ ls, ∀ x, l (Q x)=l x) ∧
      ∀ x, P x=zeroBits n → (∀ l ∈ ls, l x=false) → Q x=zeroBits n := by
  induction ls generalizing P with
  | nil => exact ⟨P,hp,hp.2,by simp,fun _ h _ => h⟩
  | cons l ls ih =>
    obtain ⟨T,ht,pt,lt,kt⟩ := extend_row hp l (linear l (by simp))
    obtain ⟨Q,hq,tq,lq,kq⟩ := ih ht (fun l hl => linear l (by simp [hl]))
    refine ⟨Q,hq, fun x => ?_, ?_, ?_⟩
    · rw [← pt (Q x),tq,pt]
    · intro a ha x
      rcases List.mem_cons.mp ha with rfl|h
      · rw [← lt (Q x),tq,lt]
      · exact lq a h x
    · intro x hx hls
      exact kq x (kt x hx (hls l (by simp))) (fun a h => hls a (by simp [h]))

theorem mem_cube {n} (x : Bits n) : x ∈ cube n := by
  induction n with
  | zero => simp [cube, show x=Fin.elim0 from funext (fun i => Fin.elim0 i)]
  | succ n ih =>
    rw [← cons_eta x]
    have ht := ih (fun i => x i.succ)
    cases x 0 <;> simp [cube, List.mem_map, ht]

theorem bridge_cubic_projection {n} (h : V n → Bool) {P} (hp : Proj P)
    (capture : ∀ x y z, third h x y z = third h (P x) (P y) (P z)) :
    let g := fun t => h t ^^ h (P t)
    (∀ x y z, third g x y z=false) ∧
    ∃ Q, Proj Q ∧ (∀ x, P (Q x)=P x) ∧
      (∀ x, Q x=zeroBits n ↔ P x=zeroBits n ∧ ∀ y, polar g x y=false) ∧
      ∀ x y, polar (fun t => h t ^^ h (Q t)) x y=false := by
  intro g
  have quad := bridge_quadratic h hp.1 capture
  have row (y : V n) : Row (fun x => polar g x y) := by
    intro a b; have hz := quad a b y
    change (polar g (bx a b) y ^^ polar g a y ^^ polar g b y)=false at hz
    change polar g (bx a b) y = (polar g a y ^^ polar g b y)
    revert hz; cases polar g (bx a b) y <;> cases polar g a y <;> cases polar g b y <;> decide
  let rows := (cube n).map (fun y x => polar g x y)
  obtain ⟨Q,hq,pq,rq,kq⟩ := extend_rows hp rows (by
    intro l hl; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hl; exact row y)
  have mem (y : V n) : (fun x => polar g x y) ∈ rows := List.mem_map.mpr ⟨y,mem_cube y,rfl⟩
  have keep (a b) := rq _ (mem b) a
  change ∀ a b, polar g (Q a) b = polar g a b at keep
  refine ⟨quad,Q,hq,pq,?_,?_⟩
  · intro x; constructor
    · intro hx
      refine ⟨by rw [← pq x,hx,lin_zero hp.1], fun y => ?_⟩
      rw [← keep x y,hx]
      simp [polar,bx_comm (zeroBits n),Bool.xor_comm]
    · rintro ⟨hx,hy⟩; apply kq x hx
      intro l hl; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hl; exact hy y
  · intro x y
    have iden : (fun t => h t ^^ h (Q t)) = fun t => g t ^^ g (Q t) := by
      funext t; simp [g,pq,Bool.xor_left_comm,Bool.xor_comm]
    rw [iden,polar_add,polar_pull g hq.1,keep,polar_symm g x (Q y),keep,polar_symm g y x]
    simp

end CharacterSumProofs.Bridge
