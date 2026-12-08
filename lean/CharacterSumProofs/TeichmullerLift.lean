import CharacterSumProofs.FrobeniusDoubling

namespace CharacterSumProofs.Frobenius
open Lean.Grind

variable {R : Type} [CommRing R]

private theorem map_cong (τ : Endo R) (d : Nat) {x y : R}
    (h : Cong (OfNat.ofNat d) x y) : Cong (OfNat.ofNat d) (τ.act x) (τ.act y) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨τ.act r, by rw [τ.add, τ.mul, τ.numeral]⟩

private theorem map_square (τ : Endo R) (x : R) : τ.act (x^2) = (τ.act x)^2 := by
  rw [show x^2 = x*x by grind, τ.mul]
  grind

/-- An inverse Frobenius followed by a square fixes a Teichmüller representative. -/
theorem teich_inverse_square (σ τ : Endo R) (inv : ∀ x, τ.act (σ.act x) = x)
    {a : R} (teich : σ.act a = a^2) : (τ.act a)^2 = a := by
  rw [← map_square, ← teich, inv]

/-- Each square gains one bit of precision, including in rings with 2-torsion. -/
theorem square_mod_four {x y : R} (h : Cong 2 x y) : Cong 4 (x^2) (y^2) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨y*r+r^2, by grind⟩

theorem square_mod_eight {x y : R} (h : Cong 4 x y) : Cong 8 (x^2) (y^2) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨y*r+2*r^2, by grind⟩

theorem teich_mod_four (σ τ : Endo R) (inv : ∀ x, τ.act (σ.act x) = x)
    {w a : R} (teich : σ.act a = a^2) (hw : Cong 2 w a) :
    Cong 4 ((τ.act w)^2) a := by
  simpa only [teich_inverse_square σ τ inv teich] using square_mod_four (map_cong τ 2 hw)

/-- The two successive inverse-Frobenius/square steps recover all three bits. -/
theorem teich_mod_eight_iterated (σ τ : Endo R) (inv : ∀ x, τ.act (σ.act x) = x)
    {w a : R} (teich : σ.act a = a^2) (hw : Cong 2 w a) :
    Cong 8 ((τ.act ((τ.act w)^2))^2) a := by
  have first := teich_mod_four σ τ inv teich hw
  simpa only [teich_inverse_square σ τ inv teich] using square_mod_eight (map_cong τ 4 first)

/-- Equivalently the inverse permutations can both precede the fourth power. -/
theorem teich_mod_eight (σ τ : Endo R) (inv : ∀ x, τ.act (σ.act x) = x)
    {w a : R} (teich : σ.act a = a^2) (hw : Cong 2 w a) :
    Cong 8 ((τ.act (τ.act w))^4) a := by
  have lift := teich_mod_eight_iterated σ τ inv teich hw
  rw [map_square, show ((τ.act (τ.act w))^2)^2 = (τ.act (τ.act w))^4 by grind] at lift
  exact lift

end CharacterSumProofs.Frobenius
