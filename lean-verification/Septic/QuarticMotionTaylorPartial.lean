import Septic.QuarticMotionTaylorSlope

/-! Записка 62. §9. Коэффициенты линейной части определяются производными на координатных осях. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
variable {f : (Fin 3 → ℂ) → ℂ} {s : Set (Fin 3)}

theorem freeze_axis (i : Fin 3) (z : Fin 3 → ℂ) :
    freeze {i}ᶜ z = Pi.single i (z i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [freeze]
  simp [freeze,hj]

theorem taylor_partial (hc : ∀ u ∈ unitPoly, ContinuousAt f u)
    (he : ∀ z, atPoint z F = f z.val) {c : ℂ}
    (ht : HasDerivAt (fun w : ℂ => f (Pi.single i w)) c 0) (z : punctured) :
    coeff (Finsupp.single i 1) (taylorMap z F) = c := by
  obtain ⟨G,hg,hd⟩ := freeze_coefficient hc he {i}ᶜ
  have hh (j : Fin 3) (hj : j ∈ ({i}ᶜ : Set (Fin 3))) :
      (Finsupp.single i (1 : ℕ)) j = 0 := Finsupp.single_eq_of_ne hj
  rw [hd z _ hh]
  exact taylor_slope (i:=i) (fun u => (hg u).trans (congrArg f (freeze_axis i _))) ht z

end Septic.QuarticMotion
