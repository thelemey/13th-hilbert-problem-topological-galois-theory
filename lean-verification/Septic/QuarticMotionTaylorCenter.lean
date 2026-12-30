import Septic.QuarticMotionFreezeCoefficient

/-! Записка 62. §9. Свободный член ряда равен значению непрерывного продолжения. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
variable {f : (Fin 3 → ℂ) → ℂ} {s : Set (Fin 3)}

theorem taylor_center (hc : ∀ u ∈ unitPoly, ContinuousAt f u)
    (he : ∀ z, atPoint z F = f z.val) (z : punctured) :
    constantCoeff (taylorMap z F) = f 0 := by
  obtain ⟨G,hg,hd⟩ := freeze_coefficient hc he univ
  have hh : G = algebraMap ℂ boundedAlgebra (f 0) := by
    apply bounded_ext
    intro w
    change atPoint w G = f 0
    rw [hg]
    congr 1
    funext j
    simp [freeze]
  rw [← coeff_zero_eq_constantCoeff_apply,hd z 0 (by simp),hh,AlgHom.commutes,
    ← c_eq_algebraMap,coeff_zero_C]

theorem trace_of_limit {g : ℂ → ℂ} {c : ℂ}
    (he : ∀ z, atPoint z F = g (z.val i)) (ht : Tendsto g (𝓝[≠] 0) (𝓝 c)) :
    axisTrace i F = algebraMap ℂ boundedAlgebra c := by
  apply (axisTrace_spec i F).unique
  intro z
  change Tendsto _ _ (𝓝 c)
  apply ht.congr'
  filter_upwards [near_hole] with w hw
  rw [he,slide_val hw,update_self]

end Septic.QuarticMotion
