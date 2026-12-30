import Septic.QuarticMotionTaylorPartial
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! Записка 62. §9. Линейные коэффициенты ряда в терминах дифференциала карты в нуле. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
variable {f : (Fin 3 → ℂ) → ℂ} {s : Set (Fin 3)}

theorem taylor_differential (hc : ∀ u ∈ unitPoly, ContinuousAt f u)
    (he : ∀ z, atPoint z F = f z.val) {D : (Fin 3 → ℂ) →L[ℂ] ℂ}
    (ht : HasFDerivAt f D 0) (z : punctured) (i : Fin 3) :
    coeff (Finsupp.single i 1) (taylorMap z F) = D (Pi.single i 1) := by
  apply taylor_partial hc he
  exact ht.comp_hasDerivAt_of_eq 0 (hasDerivAt_single i 0) (by simp)

theorem taylor_linear (hc : ∀ u ∈ unitPoly, ContinuousAt f u)
    (he : ∀ z, atPoint z F = f z.val) {D : (Fin 3 → ℂ) →L[ℂ] ℂ}
    (ht : HasFDerivAt f D 0) (z : punctured) (v : Fin 3 → ℂ) :
    ∑ i, v i * coeff (Finsupp.single i 1) (taylorMap z F) = D v := by
  simp only [taylor_differential hc he ht]
  have hv : ∑ i, v i • (Pi.single i 1 : Fin 3 → ℂ) = v := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Ne.symm h]
    simp
  calc
    _ = D (∑ i, v i • (Pi.single i 1 : Fin 3 → ℂ)) := by
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = D v := congrArg D hv

end Septic.QuarticMotion
