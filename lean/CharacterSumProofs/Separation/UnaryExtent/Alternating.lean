import CharacterSumProofs.Separation.ExtentCore

namespace CharacterSumProofs.Separation
open Lean.Grind
open scoped Classical

/-- A binary alternating form in additive field coordinates. -/
structure BinaryAlternating (K : Type) [CommRing K] where
  B : K → K → Bool
  add : ∀ x y t, B (x+y) t = (B x t ^^ B y t)
  symm : ∀ x y, B x y = B y x
  diag : ∀ x, B x x=false

namespace BinaryAlternating
variable {K : Type} [CommRing K] (F : BinaryAlternating K)

noncomputable def radical (vs : List K) :=
  vs.filter (fun x => decide (∀ y∈vs, F.B x y=false))

private theorem member {vs : List K} {x : K} :
    x∈F.radical vs ↔ x∈vs ∧ ∀ y∈vs, F.B x y=false := by simp [radical]

omit [CommRing K] in
private theorem partition_count (xs : List K) (a b : K → Bool) :
    let block := fun s t => (xs.filter (fun x => decide (a x=s ∧ b x=t))).length
    xs.length=block false false+block false true+block true false+block true true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only at ih ⊢
    cases ea : a x <;> cases eb : b x <;> simp [ea,eb] at ih ⊢ <;> omega

/-- Remove a nondegenerate hyperbolic plane. The orthogonal complement
has a quarter of the vectors and the same radical. -/
theorem rank_factor (vs : List K) (nd : vs.Nodup) (zero : 0∈vs)
    (closed : ∀ a∈vs, ∀ b∈vs, a+b∈vs) :
    ∃ p : Nat, 2^(2*p)*(F.radical vs).length=vs.length := by
  classical
  have B0 (x : K) : F.B 0 x=false := by
    have e := F.add 0 0 x; rw [AddCommMonoid.zero_add,Bool.xor_self] at e; exact e
  by_cases any : ∃ u∈vs, ∃ v∈vs, F.B u v=true
  · obtain ⟨u,hu,v,hv,uv⟩ := any
    let block := fun s t => vs.filter (fun x => decide (F.B x u=s ∧ F.B x v=t))
    let W := block false false
    have mem {x s t} : x∈block s t ↔ x∈vs ∧ F.B x u=s ∧ F.B x v=t := by simp [block]
    have w0 : 0∈W := mem.mpr ⟨zero,B0 _,B0 _⟩
    have wn : W.Nodup := nd.sublist List.filter_sublist
    have wc (a) (ha : a∈W) (b) (hb : b∈W) : a+b∈W := by
      obtain ⟨av,au,av'⟩ := mem.mp ha; obtain ⟨bv,bu,bt⟩ := mem.mp hb
      exact mem.mpr ⟨closed _ av _ bv,by rw [F.add,au,bu]; rfl, by rw [F.add,av',bt]; rfl⟩
    let shift := fun (s t : Bool) => (if t then u else 0)+(if s then v else 0)
    have props (s t : Bool) : shift s t∈vs ∧ F.B (shift s t) u=s ∧ F.B (shift s t) v=t := by
      have vu := (F.symm v u).trans uv
      cases s <;> cases t <;> simp only [shift,if_false,if_true,Bool.false_eq_true,
        F.add,F.diag,uv,vu,B0,Bool.false_xor,Bool.true_xor,Bool.not_false] <;>
        exact ⟨closed _ (by assumption) _ (by assumption),by decide,by decide⟩
    have image_le {A B : List K} (uniq : A.Nodup) (t : K)
        (maps : ∀ x∈A, x+t∈B) : A.length ≤ B.length := by
      have ni : (A.map (·+t)).Nodup := List.pairwise_map.mpr (uniq.imp (fun ne e => ne (by grind)))
      have h := nodup_card_le _ B ni (by
        intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz; exact maps x hx)
      simpa using h
    have sizes (s t : Bool) : (block s t).length=W.length := by
      obtain ⟨ht,hs₁,hs₂⟩ := props s t
      apply Nat.le_antisymm
      · apply image_le (nd.sublist List.filter_sublist) (shift s t)
        intro x hx; obtain ⟨hv,h₁,h₂⟩ := mem.mp hx
        exact mem.mpr ⟨closed _ hv _ ht,by rw [F.add,h₁,hs₁,Bool.xor_self],
          by rw [F.add,h₂,hs₂,Bool.xor_self]⟩
      · apply image_le wn (shift s t)
        intro x hx; obtain ⟨hv,h₁,h₂⟩ := mem.mp hx
        exact mem.mpr ⟨closed _ hv _ ht,by rw [F.add,h₁,hs₁,Bool.false_xor],
          by rw [F.add,h₂,hs₂,Bool.false_xor]⟩
    have count := partition_count vs (F.B · u) (F.B · v)
    change vs.length = (block false false).length + (block false true).length +
      (block true false).length + (block true true).length at count
    simp only [sizes] at count
    have less : W.length<vs.length := by have := List.length_pos_of_mem w0; omega
    have same (x) : x∈F.radical W ↔ x∈F.radical vs := by
      rw [member,member]; constructor
      · rintro ⟨xw,orth⟩
        obtain ⟨xv,xu,xv'⟩ := mem.mp xw
        refine ⟨xv,fun y yv => ?_⟩
        let s := F.B y u; let t := F.B y v
        obtain ⟨sh,h₁,h₂⟩ := props s t
        have yw : y+shift s t∈W := mem.mpr ⟨closed _ yv _ sh,
          by rw [F.add,h₁]; exact Bool.xor_self _,by rw [F.add,h₂]; exact Bool.xor_self _⟩
        have e := orth _ yw
        rw [F.symm,F.add,F.symm y x] at e
        have zx : F.B (shift s t) x=false := by
          have ux := (F.symm u x).trans xu; have vx := (F.symm v x).trans xv'
          cases s <;> cases t <;> simp [shift,F.add,ux,vx,B0]
        rwa [zx,Bool.xor_false] at e
      · rintro ⟨xv,orth⟩
        exact ⟨mem.mpr ⟨xv,orth _ hu,orth _ hv⟩,fun y hy => orth y (mem.mp hy).1⟩
    have eqLen : (F.radical W).length=(F.radical vs).length := Nat.le_antisymm
      (nodup_card_le _ _ (wn.sublist List.filter_sublist) (fun x hx => (same x).mp hx))
      (nodup_card_le _ _ (nd.sublist List.filter_sublist) (fun x hx => (same x).mpr hx))
    obtain ⟨p,hp⟩ := rank_factor W wn w0 wc
    refine ⟨p+1,?_⟩
    rw [show 2*(p+1)=2*p+2 by omega,Nat.pow_add,← eqLen]
    have scaled := congrArg (4*·) hp; grind
  · have all (x) (hx : x∈vs) (y) (hy : y∈vs) : F.B x y=false := by
      cases e : F.B x y <;> first | rfl | exact False.elim (any ⟨x,hx,y,hy,e⟩)
    have eq : F.radical vs=vs := List.filter_eq_self.mpr (fun x hx => decide_eq_true (all x hx))
    exact ⟨0,by simp [eq]⟩
termination_by vs.length
decreasing_by exact less

end BinaryAlternating
end CharacterSumProofs.Separation
