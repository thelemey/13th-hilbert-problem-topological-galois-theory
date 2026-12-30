import Septic.QuarticMotionSliceCoefficient
import Septic.QuarticMotionThreeDiagonals

/-! Записка 62. §9. Коэффициенты формального ряда по трём переменным. Правило произведения. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
open Finset (antidiagonal)

noncomputable def polyCoeff (d : TriIndex) : boundedAlgebra →+ boundedAlgebra :=
  (coeffAdd 2 (d 2)).comp ((coeffAdd 1 (d 1)).comp (coeffAdd 0 (d 0)))

theorem polyCoeff_apply (d : TriIndex) (F : boundedAlgebra) :
    polyCoeff d F = axisCoeff 2 (d 2) (axisCoeff 1 (d 1) (axisCoeff 0 (d 0) F)) :=
  rfl

theorem polyCoeff_mul (d : TriIndex) (F G : boundedAlgebra) :
    polyCoeff d (F * G) = ∑ p ∈ antidiagonal d, polyCoeff p.1 F * polyCoeff p.2 G := by
  rw [three_diagonals]
  have hs : ∀ (i : Fin 3) (n : ℕ) {α : Type} (s : Finset α) (f : α → boundedAlgebra),
      axisCoeff i n (∑ x ∈ s, f x) = ∑ x ∈ s, axisCoeff i n (f x) :=
    fun i n _ s f => map_sum (coeffAdd i n) f s
  simp only [polyCoeff_apply,axisCoeff_mul,hs,triIndex_apply]
  rfl

noncomputable def formalAt (z : punctured) (F : boundedAlgebra) : MvPowerSeries (Fin 3) ℂ :=
  fun d => atPoint z (polyCoeff d F)

theorem formalAt_coeff (z : punctured) (d : TriIndex) (F : boundedAlgebra) :
    coeff d (formalAt z F) = atPoint z (polyCoeff d F) := rfl

theorem formalAt_mul (z : punctured) (F G : boundedAlgebra) :
    formalAt z (F*G) = formalAt z F * formalAt z G := by
  apply MvPowerSeries.ext
  intro d
  simp only [coeff_mul,formalAt_coeff,polyCoeff_mul,map_sum,map_mul]

end Septic.QuarticMotion
