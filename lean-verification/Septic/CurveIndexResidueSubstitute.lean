import Septic.SeriesHensel

/-! Записка 04. §2, лемма 3. Действие на формальных рядах масштабированием переменной и заменой коэффициентов. -/
namespace Septic.CurveIndex
open PowerSeries
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F] {t : F} {β : F ≃ₐ[k] F}

noncomputable def actSeries (t : F) (β : F ≃ₐ[k] F) : F⟦X⟧ →+* F⟦X⟧ :=
  (rescale t).comp (PowerSeries.map β.toRingEquiv.toRingHom)

theorem actSeries_coeff (t : F) (β : F ≃ₐ[k] F) (f : F⟦X⟧) (n : ℕ) :
    coeff n (actSeries t β f) = t^n * β (coeff n f) := coeff_rescale _ _ _

theorem actSeries_C (t : F) (β : F ≃ₐ[k] F) (a : F) :
    actSeries t β (C a) = C (β a) := by
  ext n
  by_cases hn : n = 0 <;> simp [actSeries_coeff,coeff_C,hn]

theorem actSeries_X (t : F) (β : F ≃ₐ[k] F) :
    actSeries t β X = C t * X := by
  rw [actSeries,RingHom.comp_apply,PowerSeries.map_X,rescale_X]

theorem actSeries_residue (t : F) (β : F ≃ₐ[k] F) (f : F⟦X⟧) :
    constantCoeff (actSeries t β f) = β (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply,actSeries_coeff,pow_zero,one_mul,
    coeff_zero_eq_constantCoeff_apply]

theorem actSeries_injective (ht : t ≠ 0) (β : F ≃ₐ[k] F) :
    Function.Injective (actSeries t β) := by
  intro f g h
  ext n
  have he := congrArg (coeff n) h
  rw [actSeries_coeff,actSeries_coeff] at he
  exact β.injective (mul_left_cancel₀ (pow_ne_zero n ht) he)

end Septic.CurveIndex
