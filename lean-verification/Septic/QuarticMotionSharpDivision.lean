import Septic.QuarticMotionTraceDivision

/-! Записка 62. §9. При нулевом следе деление на координату не увеличивает верхнюю границу модуля. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

theorem slice_sharp {f : ℂ → ℂ} {B : ℝ} (h : BoundedSlice f B)
    (ht : Tendsto f (𝓝[≠] 0) (𝓝 0)) (hw : w ∈ hole) : ‖f w / w‖ ≤ B := by
  have he : fillZero f 0 = 0 := by
    rw [fillZero,update_self,ht.limUnder_eq]
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have hm : MapsTo (fillZero f) (ball 0 1) (ball (fillZero f 0) c) := by
    intro u hu
    rw [mem_ball,he,dist_zero_right]
    exact (h.bound hu).trans_lt hc
  have hd := Complex.norm_dslope_le_div_of_mapsTo_ball h.fills hm hw.1
  rwa [dslope_of_ne _ (mem_hole.mp hw).2,slope_def_field,sub_zero,fill_agrees hw,
    he,sub_zero,div_one] at hd

theorem delta_sharp {B : ℝ} (h : axisTrace i F = 0) (hb : ∀ z, ‖atPoint z F‖ ≤ B)
    (z : punctured) : ‖atPoint z (axisDelta i F)‖ ≤ B := by
  obtain ⟨f,C,hf,ef⟩ := (show HasRepresentative F.val from F.property)
  have he (w : ℂ) (hw : w ∈ hole) : f (update z.val i w) = atPoint (slide z i w) F := by
    rw [← slide_val hw]
    exact ef _
  have hs : BoundedSlice (fun w => f (update z.val i w)) B :=
    ⟨(hf.slice (poly_mono (subset_insert i ∅) (poly_point z))).regular,
      fun w hw => by rw [he w hw]; exact hb _⟩
  have ht := axisTrace_spec i F z
  rw [h,map_zero] at ht
  have hh : z.val i ∈ hole := mem_hole.mpr (z.property i).symm
  have hd := slice_sharp hs (ht.congr' (eventually_of_mem near_hole fun w hw =>
    (he w hw).symm)) hh
  have eq : atPoint z (axisDelta i F) = atPoint z F / z.val i := by
    rw [eq_div_iff (z.property i).1,mul_comm]
    change atPoint z (axisX i) * _ = _
    rw [← map_mul,axis_mul_delta,h,sub_zero]
  rw [eq]
  simpa only [update_eq_self,ef] using hd

end Septic.QuarticMotion
