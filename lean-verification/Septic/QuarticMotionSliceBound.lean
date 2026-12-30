import Septic.QuarticMotionRemovableSlice
import Mathlib.Analysis.Complex.Schwarz

/-! Записка 62. §9. Единая оценка разностного отношения после заполнения прокола. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {f : ℂ → ℂ} {B : ℝ} {z : ℂ}

theorem BoundedSlice.quotient_bound (h : BoundedSlice f B) (hz : z ∈ hole) :
    ‖(f z - fillZero f 0) / z‖ ≤ B+B+1 := by
  have hm : MapsTo (fillZero f) (ball 0 1) (ball (fillZero f 0) (B+B+1)) := by
    intro w hw
    rw [mem_ball,dist_eq_norm]
    exact lt_of_le_of_lt ((norm_sub_le _ _).trans
      (add_le_add (h.bound hw) (h.bound (mem_ball_self one_pos)))) (lt_add_one _)
  have he := Complex.norm_dslope_le_div_of_mapsTo_ball h.fills hm hz.1
  rwa [dslope_of_ne _ (mem_hole.mp hz).2,slope_def_field,sub_zero,fill_agrees hz,div_one] at he

theorem BoundedSlice.speed (h : BoundedSlice f B) (hz : z ∈ hole) :
    dist (f z) (fillZero f 0) ≤ (B+B+1)*‖z‖ := by
  have he := h.quotient_bound hz
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (mem_hole.mp hz).2)] at he
  rwa [dist_eq_norm]

end Septic.QuarticMotion
