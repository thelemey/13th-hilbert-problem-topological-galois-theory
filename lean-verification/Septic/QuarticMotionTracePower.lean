import Septic.QuarticMotionPowerPull
import Septic.QuarticMotionTraceDivision

/-! Записка 62. §9. Совместимость следа со степенной заменой. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
variable {m : ℕ}

theorem power_slide (hm : 0 < m) (hw : w ∈ hole) :
    diskPower hm (slide z i w) = slide (diskPower hm z) i (w^m) := by
  apply Subtype.ext
  rw [slide_val (power_hole hm hw)]
  change (fun j => (slide z i w).val j ^ m) =
    update (fun j => z.val j ^ m) i (w^m)
  rw [slide_val hw,power_update]

theorem trace_power (hm : 0 < m) (i : Fin 3) (F : boundedAlgebra) :
    axisTrace i (powerPull hm F) = powerPull hm (axisTrace i F) := by
  apply (axisTrace_spec i (powerPull hm F)).unique
  intro z
  rw [point_power]
  have ht : Tendsto (fun w : ℂ => w^m) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_pow hm.ne'] using
        (show Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).pow m
    filter_upwards [near_hole] with w hw
    exact (mem_hole.mp (power_hole hm hw)).2
  apply ((axisTrace_spec i F (diskPower hm z)).comp ht).congr'
  filter_upwards [near_hole] with w hw
  rw [Function.comp_apply,point_power,power_slide hm hw]

theorem pull_expansion (hm : 0 < m) (i : Fin 3) (F : boundedAlgebra) :
    powerPull hm F =
      powerPull hm (axisTrace i F) + axisX i ^ m * powerPull hm (axisDelta i F) := by
  simpa only [map_add,map_mul,pull_coordinate] using
    congrArg (powerPull hm) (trace_expansion i F)

end Septic.QuarticMotion
