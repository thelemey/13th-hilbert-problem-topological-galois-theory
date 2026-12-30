import Septic.QuarticMotionShiftCoefficient
import Septic.QuarticMotionTaylorHom

/-! Записка 62. §9. Координатная функция переходит в соответствующую формальную переменную. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
open Finset (antidiagonal)

theorem triIndex_eq (d e : TriIndex) :
    d = e ↔ d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 := by
  constructor
  · rintro rfl
    simp
  rintro ⟨h0,h1,h2⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem polyCoeff_variable (d : TriIndex) (j : Fin 3) :
    polyCoeff d (axisX j) = if d = Finsupp.single j 1 then 1 else 0 := by
  have he (i : Fin 3) (n : ℕ) (j : Fin 3) :
      axisCoeff i n (axisX j) =
        if n = Finsupp.single j 1 i then (if j = i then 1 else axisX j) else 0 := by
    by_cases h : j = i
    · subst j
      simp only [axisCoeff_variable,Finsupp.single_eq_same,if_true]
    simp only [axisCoeff_fixed (trace_other h),Finsupp.single_eq_of_ne (Ne.symm h),h,if_false]
  have ho (i : Fin 3) := axisCoeff_fixed (map_one (axisTrace i))
  rw [polyCoeff_apply]
  simp only [triIndex_eq]
  have hi (i : Fin 3) (n : ℕ) (p : Prop) [Decidable p] (x : boundedAlgebra) :
      axisCoeff i n (if p then x else 0) = if p then axisCoeff i n x else 0 := by
    split <;> simp [axisCoeff_zero]
  fin_cases j <;> simp [he,hi,ho,ite_and]

theorem taylor_variable (z : punctured) (i : Fin 3) :
    taylorMap z (axisX i) = X i := by
  apply MvPowerSeries.ext
  intro d
  rw [taylor_coeff,polyCoeff_variable,coeff_X]
  split <;> simp

end Septic.QuarticMotion
