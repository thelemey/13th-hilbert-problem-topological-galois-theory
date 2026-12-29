import Septic.MovingMate

/-! Записка 49, §§4–7. Совместимость замены Вейерштрасса
с секущими, касательными и взятием противоположной точки. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine
open scoped Classical
variable {M : Type} [Field M] {W : WeierstrassCurve M} (C : VariableChange M)
    {x y w t : M}

theorem changeX_injective : Function.Injective (changeX C) := by
  intro x y he
  exact sub_left_inj.mp ((div_left_inj' (pow_ne_zero 2 C.u.ne_zero)).mp he)

theorem changeY_injective (x : M) : Function.Injective (changeY C x) := by
  intro y z he
  exact sub_left_inj.mp (sub_left_inj.mp ((div_left_inj' (pow_ne_zero 3 C.u.ne_zero)).mp he))

theorem change_negY (W : WeierstrassCurve M) (x y : M) :
    (C • W).toAffine.negY (changeX C x) (changeY C x y) = changeY C x (W.toAffine.negY x y) := by
  simp only [negY,toAffine,variableChange_a₁,variableChange_a₃,Units.val_inv_eq_inv_val,
    changeX,changeY]
  have hu := C.u.ne_zero
  field_simp
  ring

theorem change_vertical (W : WeierstrassCurve M) :
    (changeX C x = changeX C w ∧
      changeY C x y = (C • W).toAffine.negY (changeX C w) (changeY C w t)) ↔
      x = w ∧ y = W.toAffine.negY w t := by
  rw [change_negY,(changeX_injective C).eq_iff]
  by_cases hx : x = w
  · rw [hx,(changeY_injective C w).eq_iff]
  · simp [hx]

theorem change_slope (h₁ : W.toAffine.Equation x y) (h₂ : W.toAffine.Equation w t)
    (h : ¬(x = w ∧ y = W.toAffine.negY w t)) :
    (C • W).toAffine.slope (changeX C x) (changeX C w) (changeY C x y) (changeY C w t) =
      (W.toAffine.slope x w y t - C.s)/(C.u:M) := by
  have hu := C.u.ne_zero
  by_cases hx : x = w
  · subst w
    have hn := (change_vertical (x := x) (y := y) (w := x) (t := t) C W).not.mpr h
    rw [slope_of_Y_ne rfl (fun he => hn ⟨rfl,he⟩),
      slope_of_Y_ne rfl (fun he => h ⟨rfl,he⟩),change_negY]
    have hy : y = t := Y_eq_of_Y_ne h₁ h₂ rfl (fun he => h ⟨rfl,he⟩)
    subst t
    have hd : y - W.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr (fun he => h ⟨rfl,he⟩)
    rw [show changeY C x y - changeY C x (W.toAffine.negY x y) =
      (y - W.toAffine.negY x y)/(C.u:M)^3 by unfold changeY; ring]
    simp only [toAffine,variableChange_a₁,variableChange_a₂,variableChange_a₄,
      Units.val_inv_eq_inv_val,changeX,changeY]
    field_simp
    unfold negY
    ring
  · rw [slope_of_X_ne ((changeX_injective C).ne hx),slope_of_X_ne hx]
    have hd := sub_ne_zero.mpr hx
    rw [show changeX C x - changeX C w = (x-w)/(C.u:M)^2 by unfold changeX; ring]
    unfold changeY
    field_simp
    ring

end Septic.Diagram.Pointed
