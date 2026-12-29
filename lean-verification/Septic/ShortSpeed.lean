import Septic.AdditionSpeed

/-! Записка 49, §7. Короткая модель и формула для скорости
суммы двух конечных точек с невертикальной хордой. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {d : Derivation F M M} {x y r s m z w a b u v : M}

structure Fixed (d : Derivation F M M) (W : WeierstrassCurve M) : Prop where
  a1 : W.a₁ = 0
  a2 : W.a₂ = 0
  a3 : W.a₃ = 0
  a4 : d W.a₄ = 0
  a6 : d W.a₆ = 0

variable {W : WeierstrassCurve M}

theorem Fixed.formula (h : Fixed d W) (hp : W.toAffine.Nonsingular x y) :
    y^2 = x^3+W.a₄*x+W.a₆ ∧ (y ≠ 0 ∨ 3*x^2+W.a₄ ≠ 0) := by
  refine ⟨by simpa [equation_iff,toAffine,h.a1,h.a2,h.a3] using hp.1,?_⟩
  by_cases hy : y = 0
  · subst y
    have hh := ((nonsingular_iff' _ _).mp hp).2
    right
    intro hz
    simp [toAffine,h.a1,h.a2,h.a3,hz] at hh
  exact Or.inl hy

set_option maxHeartbeats 550000 in
theorem Fixed.sum (h : Fixed d W) (hp : W.toAffine.Nonsingular x y)
    (hq : W.toAffine.Nonsingular r s) (hn : ¬(x = r ∧ y = W.toAffine.negY r s)) :
    let m := W.toAffine.slope x r y s
    let z := W.toAffine.addX x r m
    let w := W.toAffine.addY x r y m
    Speed d W.a₄ z w (d x/y+d r/s) := by
  intro m z w
  have hz : z = m^2-x-r := by simp [z,toAffine,h.a1,h.a2]
  have hw : w = m*(x-z)-y := by
    simp only [w,addY,negY,negAddY,z,toAffine,h.a1,h.a3]
    ring
  obtain ⟨h₁,h₂⟩ := h.formula hp
  obtain ⟨h₃,h₄⟩ := h.formula hq
  have hu := speed d h.a4 h.a6 h₁ h₂
  have hv := speed d h.a4 h.a6 h₃ h₄
  by_cases hx : x = r
  · subst r
    have hy : y ≠ W.toAffine.negY x s := fun he => hn ⟨rfl,he⟩
    have he : y = s := (sq_eq_sq_iff_eq_or_eq_neg.mp (h₁.trans h₃.symm)).resolve_right
      (by simpa [negY,toAffine,h.a1,h.a3] using hy)
    subst s
    have hn' : y ≠ 0 := by intro hh; subst y; simp [toAffine,negY,h.a1,h.a3] at hy
    have hm : 3*x^2+W.a₄ = 2*m*y := by
      have hh := (div_eq_iff (sub_ne_zero.mpr hy)).mp (slope_of_Y_ne rfl hy).symm
      simp only [negY,toAffine,h.a1,h.a2,h.a3] at hh
      unfold m
      linear_combination hh
    exact sum_speed hu hu (by ring) hz hw (by rw [hm]; ring)
      (tangent_rate hu h.a4 hn' hm hz)
  have hl : m*(x-r) = y-s := by
    unfold m
    rw [slope_of_X_ne hx,div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  obtain ⟨ha,hb⟩ := gradients h₁ h₃ hx hl hz
  exact sum_speed hu hv hl hz hw ha (slope_rate hu hv hx hl ha hb)

end Septic.InvariantForm
