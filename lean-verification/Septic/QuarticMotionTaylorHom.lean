import Septic.QuarticMotionTaylorProduct

/-! Записка 62. §9. Гомоморфизм в кольцо формальных рядов, полученный последовательным делением. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
open Finset (antidiagonal)

theorem triIndex_eq_zero (d : TriIndex) :
    d = 0 ↔ d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
  constructor
  · rintro rfl
    simp
  rintro ⟨h0,h1,h2⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem polyCoeff_fixed (h : ∀ i, axisTrace i F = F) (d : TriIndex) :
    polyCoeff d F = if d = 0 then F else 0 := by
  rw [polyCoeff_apply,axisCoeff_fixed (h 0)]
  simp only [triIndex_eq_zero]
  by_cases h0 : d 0 = 0
  · rw [if_pos h0,axisCoeff_fixed (h 1)]
    by_cases h1 : d 1 = 0
    · simp [h0,h1,axisCoeff_fixed (h 2)]
    simp [h1,axisCoeff_zero]
  simp [h0,axisCoeff_zero]

noncomputable def taylorMap (z : punctured) :
    boundedAlgebra →ₐ[ℂ] MvPowerSeries (Fin 3) ℂ where
  toFun := formalAt z
  map_mul' := formalAt_mul z
  map_one' := by
    apply MvPowerSeries.ext
    intro d
    rw [formalAt_coeff,polyCoeff_fixed (fun i => map_one (axisTrace i)),coeff_one]
    split <;> simp
  map_zero' := by
    apply MvPowerSeries.ext
    intro d
    simp only [formalAt_coeff,map_zero]
  map_add' F G := by
    apply MvPowerSeries.ext
    intro d
    simp only [formalAt_coeff,map_add]
  commutes' c := by
    apply MvPowerSeries.ext
    intro d
    rw [formalAt_coeff,polyCoeff_fixed (fun i => (axisTrace i).commutes c),
      ← c_eq_algebraMap,coeff_C]
    split <;> simp

theorem taylor_coeff (z : punctured) (d : TriIndex) (F : boundedAlgebra) :
    coeff d (taylorMap z F) = atPoint z (polyCoeff d F) := rfl

end Septic.QuarticMotion
