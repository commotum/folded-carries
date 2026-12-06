import CharacterSumProofs.Separation.ExtentCore

namespace CharacterSumProofs.Separation
open Lean.Grind

variable {K : Type} [Field K]

/-- Only the forward embedding and its fixed points enter the root estimate. -/
structure BinaryGenerator (K : Type) [Field K] where
  S : K → K
  add : ∀ x y, S (x+y) = S x + S y
  mul : ∀ x y, S (x*y) = S x * S y
  one : S 1 = 1
  nz : ∀ x, x ≠ 0 → S x ≠ 0
  fixed : ∀ x, S x = x → x = 0 ∨ x = 1

theorem BinaryGenerator.sub (g : BinaryGenerator K) (x y : K) : g.S (x-y) = g.S x - g.S y := by
  have e := g.add (x-y) y
  rw [show x-y+y=x by grind] at e; grind

inductive SigmaPoly (K : Type) : Nat → Type
  | top (a : K) : SigmaPoly K 0
  | cons {k} (a : K) (tail : SigmaPoly K k) : SigmaPoly K (k+1)

namespace SigmaPoly
def eval (g : BinaryGenerator K) : {k : Nat} → SigmaPoly K k → K → K
  | _, .top a, x => a*x
  | _, .cons a p, x => a*x + eval g p (g.S x)

def lead : {k : Nat} → SigmaPoly K k → K
  | _, .top a => a
  | _, .cons _ p => lead p

def total : {k : Nat} → SigmaPoly K k → K
  | _, .top a => a
  | _, .cons a p => a + total p

def scaled (g : BinaryGenerator K) : {k : Nat} → SigmaPoly K k → K → SigmaPoly K k
  | _, .top a, u => .top (a*u)
  | _, .cons a p, u => .cons (a*u) (scaled g p (g.S u))

theorem scaled_eval (g : BinaryGenerator K) {k} (p : SigmaPoly K k) (u y : K) :
    (p.scaled g u).eval g y = p.eval g (u*y) := by
  induction p generalizing u y with
  | top a => simp only [scaled,eval]; grind
  | cons a p ih => simp only [scaled,eval,g.mul,ih]; grind

theorem scaled_lead (g : BinaryGenerator K) {k} (p : SigmaPoly K k) (hu : u ≠ 0)
    (hp : p.lead ≠ 0) : (p.scaled g u).lead ≠ 0 := by
  induction p generalizing u with
  | top a => intro e; exact (Field.of_mul_eq_zero e).elim hp hu
  | cons a p ih => exact ih (g.nz u hu) hp

theorem total_eval (g : BinaryGenerator K) {k} (p : SigmaPoly K k) : p.eval g 1 = p.total := by
  induction p <;> simp [eval,total,g.one,Semiring.mul_one, *]

/-- Suffix sums are the coefficients of the right quotient by S−1. -/
def suffix : {k : Nat} → SigmaPoly K k → SigmaPoly K k
  | _, .top a => .top a
  | _, .cons a p => .cons (a+p.total) p.suffix

theorem suffix_lead {k} (p : SigmaPoly K k) : p.suffix.lead = p.lead := by
  induction p <;> simp [suffix,lead, *]

theorem telescope (g : BinaryGenerator K) {k} (p : SigmaPoly K k) (y : K) :
    p.suffix.eval g (g.S y-y) = p.eval g (g.S y) - p.total*y := by
  induction p generalizing y with
  | top a => simp only [suffix,eval,total]; grind
  | cons a p ih => simp only [suffix,eval,total,g.sub,ih]; grind

private theorem root_cover (g : BinaryGenerator K) (k : Nat) (p : SigmaPoly K k) (hp : p.lead ≠ 0) :
    ∃ xs : List K, xs.length ≤ 2^k ∧ ∀ x, p.eval g x=0 → x∈xs := by
  classical
  induction k with
  | zero =>
    cases p with
    | top a =>
      refine ⟨[0],by simp,fun x hx => ?_⟩
      have := (Field.of_mul_eq_zero hx).resolve_left hp; simp [this]
  | succ k ih =>
    by_cases existsRoot : ∃ u, u≠0 ∧ p.eval g u=0
    · obtain ⟨u,hu,root⟩ := existsRoot
      cases p with
      | cons a tail =>
        let p := cons a tail
        let t := tail.scaled g (g.S u)
        have sumzero : a*u+t.total=0 := by
          have h := scaled_eval g p u 1
          rw [total_eval,Semiring.mul_one,root] at h; exact h
        have leading : t.suffix.lead≠0 := by
          rw [suffix_lead]; exact scaled_lead g tail (g.nz u hu) hp
        obtain ⟨zs,hz,cover⟩ := ih t.suffix leading
        let pre (z : K) := if e : ∃ y, g.S y-y=z then Classical.choose e else 0
        have lift (y : K) : g.S (pre (g.S y-y)) - pre (g.S y-y) = g.S y-y := by
          dsimp only [pre]; rw [dif_pos (show ∃ v, g.S v-v=g.S y-y from ⟨y,rfl⟩)]
          exact Classical.choose_spec (show ∃ v, g.S v-v=g.S y-y from ⟨y,rfl⟩)
        refine ⟨zs.map (fun z => u*pre z) ++ zs.map (fun z => u*(pre z+1)), ?_, ?_⟩
        · simp [Nat.pow_succ]; omega
        · intro x hx
          let y := x/u
          have xy : u*y=x := by rw [CommSemiring.mul_comm]; exact Field.div_mul_cancel hu
          have scaledRoot := scaled_eval g p u y
          rw [xy,hx] at scaledRoot
          change a*u*y+t.eval g (g.S y)=0 at scaledRoot
          have reduced := t.telescope g y
          have mult := congrArg (· * y) sumzero
          have hzmem := cover (g.S y-y) (by grind)
          have eqn := lift y
          have fix : g.S (y-pre (g.S y-y))=y-pre (g.S y-y) := by rw [g.sub]; grind
          rcases g.fixed _ fix with eq|eq
          · apply List.mem_append_left; apply List.mem_map.mpr
            exact ⟨g.S y-y,hzmem,by rw [show pre (g.S y-y)=y by grind,xy]⟩
          · apply List.mem_append_right; apply List.mem_map.mpr
            exact ⟨g.S y-y,hzmem,by rw [show pre (g.S y-y)+1=y by grind,xy]⟩
    · refine ⟨[0],Nat.two_pow_pos _ ,?_⟩
      intro x hx
      have z : x=0 := Classical.byContradiction (fun ne => existsRoot ⟨x,ne,hx⟩)
      simp [z]

end SigmaPoly

theorem sigma_poly_ker_dim_le_deg (g : BinaryGenerator K) {k} (p : SigmaPoly K k)
    (hp : p.lead ≠ 0) (roots : List K) (nd : roots.Nodup) (h : ∀ x∈roots, p.eval g x=0) :
    roots.length ≤ 2^k := by
  obtain ⟨ys,len,cover⟩ := SigmaPoly.root_cover g k p hp
  exact Nat.le_trans (nodup_card_le roots ys nd (fun x hx => cover x (h x hx))) len

end CharacterSumProofs.Separation
