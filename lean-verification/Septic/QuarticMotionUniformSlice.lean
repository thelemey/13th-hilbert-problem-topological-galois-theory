import Septic.QuarticMotionSliceBound
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Записка 62. §9. Голоморфность значения продолжения по второму аргументу. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {f : ℂ → ℂ} {B : ℝ} {z : ℂ}

theorem slice_uniform {F : ℂ → ℂ → ℂ} {U : Set ℂ}
    (h : ∀ w ∈ U, BoundedSlice (fun z => F z w) B) :
    TendstoUniformlyOn F (fun w => fillZero (fun z => F z w) 0) (𝓝[≠] 0) U := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hc : ContinuousAt (fun z : ℂ => (B+B+1)*‖z‖) 0 :=
    continuousAt_const.mul continuousAt_id.norm
  have ho := hc.continuousWithinAt (s:={0}ᶜ)
  have he : (B+B+1)*‖(0 : ℂ)‖ < ε := by simpa using hε
  filter_upwards [near_hole, (tendsto_order.mp ho).2 ε he] with z hz hsmall
  intro w hw
  rw [dist_comm]
  exact ((h w hw).speed hz).trans_lt hsmall

theorem slice_regular {F : ℂ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ w ∈ U, BoundedSlice (fun z => F z w) B)
    (hr : ∀ z ∈ hole, DifferentiableOn ℂ (F z) U) :
    DifferentiableOn ℂ (fun w => fillZero (fun z => F z w) 0) U := by
  exact (slice_uniform h).tendstoLocallyUniformlyOn.differentiableOn
    (eventually_of_mem near_hole hr) hU

end Septic.QuarticMotion
