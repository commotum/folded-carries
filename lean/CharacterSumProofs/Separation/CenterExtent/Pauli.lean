import CharacterSumProofs.Separation.ExtentCore

namespace CharacterSumProofs.Separation
open Lean.Grind

/-- Unsigned leaf Paulis in trace-dual field coordinates (two translations
and their two modulation masks). -/
structure LeafPauli (K : Type) (r : Nat) where
  x : Fin r → K
  y : Fin r → K
  u : Fin r → K
  v : Fin r → K

namespace LeafPauli
variable {K : Type} [Field K] {r : Nat}

def plus (a b : LeafPauli K r) : LeafPauli K r :=
  ⟨fun i => a.x i+b.x i,fun i => a.y i+b.y i,fun i => a.u i+b.u i,fun i => a.v i+b.v i⟩

/-- Translation of the graph phase Tr(z x·y) determines its modulation. -/
def graph (z : K) (a : LeafPauli K r) := (∀ i, a.u i=z*a.y i) ∧ (∀ i, a.v i=z*a.x i)

theorem graph_sum_inj {z w : K} (ne : z≠w) {a b c d : LeafPauli K r}
    (ha : graph z a) (hb : graph w b) (hc : graph z c) (hd : graph w d)
    (eqn : plus a b=plus c d) : a=c ∧ b=d := by
  have solve {p q p' q' : K} (s : p+q=p'+q') (t : z*p+w*q=z*p'+w*q') :
      p=p' ∧ q=q' := by
    have e : (z-w)*(p-p')=0 := by have := congrArg (w*·) s; grind
    rcases Field.of_mul_eq_zero e with e|e
    · exact False.elim (ne (by grind))
    · constructor <;> grind
  have x (i) := solve (congrArg (fun l => l.x i) eqn) (by
    have e := congrArg (fun l => l.v i) eqn
    simpa only [plus,ha.2,hb.2,hc.2,hd.2] using e)
  have y (i) := solve (congrArg (fun l => l.y i) eqn) (by
    have e := congrArg (fun l => l.u i) eqn
    simpa only [plus,ha.1,hb.1,hc.1,hd.1] using e)
  have extLabel {p q : LeafPauli K r} {t : K} (hp : graph t p) (hq : graph t q)
      (xx : ∀ i, p.x i=q.x i) (yy : ∀ i, p.y i=q.y i) : p=q := by
    have uu := funext (fun i => (hp.1 i).trans ((congrArg (t*·) (yy i)).trans (hq.1 i).symm))
    have vv := funext (fun i => (hp.2 i).trans ((congrArg (t*·) (xx i)).trans (hq.2 i).symm))
    cases p; cases q
    exact LeafPauli.mk.injEq .. |>.mpr ⟨funext xx,funext yy,uu,vv⟩
  exact ⟨extLabel ha hc (fun i => (x i).1) (fun i => (y i).1),
    extLabel hb hd (fun i => (x i).2) (fun i => (y i).2)⟩

noncomputable def common (S : List (LeafPauli K r)) (z : K) : List (LeafPauli K r) := by
  classical exact S.filter (fun a => decide (graph z a))

theorem common_card_product (S : List (LeafPauli K r)) (nd : S.Nodup)
    (closed : ∀ a∈S, ∀ b∈S, plus a b ∈ S) (z w : K) (ne : z≠w) :
    (common S z).length*(common S w).length ≤ S.length := by
  classical
  let A := common S z
  let B := common S w
  let image := A.flatMap (fun a => B.map (plus a))
  have mem {j a} : a ∈ common S j ↔ a∈S ∧ graph j a := by simp [common]
  have dup (j) : (common S j).Nodup := nd.sublist (List.filter_sublist)
  have inj {a c} (h : a∈A) (h' : c∈A) {b d} (t : b∈B) (t' : d∈B)
      (e : plus a b=plus c d) : a=c ∧ b=d :=
    graph_sum_inj ne (mem.mp h).2 (mem.mp t).2 (mem.mp h').2 (mem.mp t').2 e
  have good : image.Nodup := by
    apply List.pairwise_flatMap.mpr; constructor
    · intro a ha; apply List.pairwise_map.mpr
      exact (dup w).imp_of_mem (fun hb hd h e => h (inj ha ha hb hd e).2)
    · apply (dup z).imp_of_mem
      intro a c ha hc h v hv v' hv' eq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv'
      exact h (inj ha hc hb hd eq).1
  have bound := nodup_card_le image S good (by
    intro v hv; obtain ⟨a,ha,t⟩ := List.mem_flatMap.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp t
    exact closed a (mem.mp ha).1 b (mem.mp hb).1)
  have len (L : List (LeafPauli K r)) : (L.flatMap (fun a => B.map (plus a))).length=L.length*B.length := by
    induction L with
    | nil => simp
    | cons a l ih => simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.add_mul]; grind
  exact (len A) ▸ bound

end LeafPauli

end CharacterSumProofs.Separation
