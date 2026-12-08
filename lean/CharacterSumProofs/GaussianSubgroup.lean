import Init

/-! The order-two residue in a binary Gaussian period subgroup. We use
ordinary residues in `Fin p`, without choosing a generator of the units. -/

namespace CharacterSumProofs.Gaussian

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem divisor_or {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with hg | hg
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left h)
  · exact Or.inl (hg ▸ Nat.gcd_dvd_right p a)

/-- The binary period excludes the prime 2. For every other period prime,
odd degree forces even subgroup order. -/
theorem type_even {p t n : Nat} (hp : Prime p) (hp₂ : 2 < p)
    (period : p = t*n+1) (odd : n%2 = 1) : t%2 = 0 := by
  have nd : ¬2 ∣ p := fun hd => by rcases hp.2 2 hd with e | e <;> omega
  have po : p%2 = 1 := by omega
  rw [period, Nat.add_mod, Nat.mul_mod, odd] at po
  omega

/-- In characteristic two, the residue of two cannot be a generator of
the unit quotient when the period prime itself is two. -/
theorem binary_period_gt_two {p : Nat} (hp : Prime p) (unitTwo : ∃ v, (2*v)%p=1) :
    2 < p := by
  obtain ⟨v,hv⟩ := unitTwo
  have := hp.1
  apply Classical.byContradiction
  intro h
  have e : p=2 := by omega
  subst p
  simp at hv

private theorem bezout (a b : Nat) : ∃ x y : Int, (a.gcd b : Int) = a*x+b*y := by
  induction a, b using Nat.gcd.induct with
  | case1 n => exact ⟨0,1, by simp⟩
  | case2 m n _ ih =>
    obtain ⟨x,y,hxy⟩ := ih
    have eqn := congrArg (fun k : Nat => (k : Int)) (Nat.mod_add_div n m)
    simp only [Int.natCast_add, Int.natCast_mul] at eqn
    refine ⟨y-(n/m : Nat)*x,x,?_⟩
    rw [Nat.gcd_rec, hxy]
    grind

private theorem val_one {p} [NeZero p] (hp : 1 < p) : (1 : Fin p).val = 1 := by
  change 1 % p = 1
  exact Nat.mod_eq_of_lt hp

/-- Every nonzero residue modulo a prime has a multiplicative inverse. -/
theorem prime_inverse {p : Nat} [NeZero p] (hp : Prime p) (u : Fin p) (hu : u ≠ 0) :
    ∃ v : Fin p, u*v = 1 := by
  have hg : u.val.gcd p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right u.val p) with e | e
    · exact e
    · have hd : p ∣ u.val := by
        simpa only [e] using (Nat.gcd_dvd_left u.val p)
      exact (hu (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd u.isLt))).elim
  obtain ⟨x,y,hxy⟩ := bezout u.val p
  rw [hg] at hxy
  have pp : 0 < (p : Int) := by have := hp.1; omega
  have l := Int.emod_lt_of_pos x pp
  have z := Int.emod_nonneg x (Int.ne_of_gt pp)
  let v : Fin p := ⟨(x%p).toNat, by omega⟩
  refine ⟨v,Fin.ext ?_⟩
  rw [Fin.val_mul, val_one hp.1]
  have hv : (v.val : Int) = x%p := Int.toNat_of_nonneg z
  have eqn : ((u.val : Int)*x)%p = 1 := by
    have := congrArg (fun k : Int => k%(p:Int)) hxy.symm
    simpa only [Int.add_mul_emod_self_left, Int.natCast_one,
      Int.emod_eq_of_lt (by decide : 0 ≤ (1:Int)) (by have := hp.1; omega : (1:Int) < p)] using this
  have eq' : ((u.val : Int)*v.val)%p = 1 := by
    rw [hv, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, eqn]
  exact_mod_cast eq'

private theorem inverse_unique {p : Nat} [NeZero p] (hp : Prime p)
    {x y z : Fin p} (hy : x*y = 1) (hz : x*z = 1) : y = z := by
  have hy' : (x.val*y.val)%p = 1 := (congrArg Fin.val hy).trans (val_one hp.1)
  have hz' : (x.val*z.val)%p = 1 := (congrArg Fin.val hz).trans (val_one hp.1)
  apply Fin.ext
  calc y.val = (y.val*((x.val*z.val)%p))%p := by simp [hz', Nat.mod_eq_of_lt y.isLt]
       _ = (z.val*((x.val*y.val)%p))%p := by simp only [Nat.mul_mod_mod]; congr 1; grind
       _ = z.val := by simp [hy', Nat.mod_eq_of_lt z.isLt]

private theorem self_inverse {p : Nat} [NeZero p] (hp : Prime p) (u : Fin p)
    (hu : u*u = 1) : u = 1 ∨ u = -1 := by
  have e : u.val*u.val%p = 1 := (congrArg Fin.val hu).trans (val_one hp.1)
  have pos : 0 < u.val := by
    apply Classical.byContradiction
    intro neg
    have z : u.val=0 := by omega
    simp [z] at e
  have diff : u.val*u.val-1 = (u.val-1)*(u.val+1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [hk, Nat.succ_sub_one]
    grind
  have dvd : p ∣ (u.val-1)*(u.val+1) := by
    have h := Nat.mod_add_div (u.val*u.val) p
    rw [e] at h
    exact ⟨u.val*u.val / p, by omega⟩
  rcases divisor_or hp dvd with h | h
  · have z := Nat.eq_zero_of_dvd_of_lt h (by have := u.isLt; omega)
    exact Or.inl (Fin.ext (by rw [val_one hp.1]; omega))
  · have lb := Nat.le_of_dvd (by omega) h
    have un : (1 : Fin p) ≠ 0 := fun eq => by
      have he := congrArg Fin.val eq
      rw [val_one hp.1] at he
      contradiction
    exact Or.inr (Fin.ext (by rw [Fin.val_neg, if_neg un, val_one hp.1]; have := u.isLt; omega))

/-- A symmetric matching with a unique distinct partner has even cardinality. -/
private theorem matching_even {α : Type} [DecidableEq α] (R : α → α → Prop)
    (sym : ∀ {x y}, R x y → R y x) (uniq : ∀ {x y z}, R x y → R x z → y=z)
    (xs : List α) (nd : xs.Nodup) (free : ∀ x ∈ xs, ¬R x x)
    (total : ∀ x ∈ xs, ∃ y ∈ xs, R x y) : xs.length%2 = 0 := by
  cases name : xs with
  | nil => rfl
  | cons a tail =>
    subst xs
    obtain ⟨b,hb,hab⟩ := total a (by simp)
    have ba : b ≠ a := fun eq => free a (by simp) (eq ▸ hab)
    have bm : b ∈ tail := (List.mem_cons.mp hb).resolve_left ba
    have ht := (List.nodup_cons.mp nd).2
    have eqn := matching_even R sym uniq (tail.erase b) (ht.erase _) (fun x hx =>
      free x (List.mem_cons_of_mem _ (List.mem_of_mem_erase hx))) (by
        intro x hx
        obtain ⟨xb,xt⟩ := ht.mem_erase_iff.mp hx
        obtain ⟨y,hy,hxy⟩ := total x (List.mem_cons_of_mem _ xt)
        have ya : y ≠ a := fun eq => xb (uniq (sym (eq ▸ hxy)) hab)
        have yb : y ≠ b := fun eq => (List.nodup_cons.mp nd).1
          (uniq (sym (eq ▸ hxy)) (sym hab) ▸ xt)
        exact ⟨y,ht.mem_erase_iff.mpr ⟨yb,(List.mem_cons.mp hy).resolve_left ya⟩,hxy⟩)
    rw [List.length_erase_of_mem bm] at eqn
    have := List.length_pos_of_mem bm
    simp only [List.length_cons]
    omega
termination_by xs.length
decreasing_by simp [name, List.length_erase_of_mem bm]; omega

/-- Every even-order subgroup of prime residues contains `-1`. Inverse closure
and the presence of the identity are the only subgroup laws used here. -/
theorem negOne_mem {p : Nat} [NeZero p] (hp : Prime p) (H : List (Fin p))
    (nd : H.Nodup) (one : 1 ∈ H) (inv : ∀ x ∈ H, ∃ y ∈ H, x*y = 1)
    (even : H.length%2 = 0) : (-1 : Fin p) ∈ H := by
  apply Classical.byContradiction
  intro absent
  have sym {x y : Fin p} (h : x*y = 1) : y*x = 1 := by
    apply Fin.ext
    rw [Fin.val_mul, Nat.mul_comm]
    exact congrArg Fin.val h
  have left := matching_even (fun x y : Fin p => x*y=1) sym (inverse_unique hp)
    (H.erase 1) (nd.erase _) (by
      intro x hx hxx
      obtain ⟨hne,hm⟩ := nd.mem_erase_iff.mp hx
      rcases self_inverse hp x hxx with h | h
      · exact hne h
      · exact absent (h ▸ hm)) (by
      intro x hx
      obtain ⟨hne,hm⟩ := nd.mem_erase_iff.mp hx
      obtain ⟨y,hy,hxy⟩ := inv x hm
      have yne : y ≠ 1 := by
        rintro rfl
        apply hne
        apply Fin.ext
        have he := congrArg Fin.val hxy
        simpa only [Fin.val_mul, val_one hp.1, Nat.mul_one, Nat.mod_eq_of_lt x.isLt] using he
      exact ⟨y,nd.mem_erase_iff.mpr ⟨yne,hy⟩,hxy⟩)
  rw [List.length_erase_of_mem one] at left
  have := List.length_pos_of_mem one
  omega

end CharacterSumProofs.Gaussian
