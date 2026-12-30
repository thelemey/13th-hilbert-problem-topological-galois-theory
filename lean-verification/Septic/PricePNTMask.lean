import Septic.PricePNTKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Записка 58. §3. Нижняя оценка вклада интервала фиксированной ширины. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section
open Set
variable {f : ℝ → ℝ} {a B C δ ε x y : ℝ}

def mask (ε C R t : ℝ) : ℝ := (if |t| ≤ R then ε else -C) * K t

theorem mask_bound (ε C R t : ℝ) : ‖mask ε C R t‖ ≤ (|ε|+|C|) * K t := by
  rw [mask,Real.norm_eq_abs,abs_mul,abs_of_nonneg (K_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (K_nonneg _)
  split
  · exact le_add_of_nonneg_right (abs_nonneg _)
  rw [abs_neg]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem mask_int (ε C R : ℝ) : Integrable (mask ε C R) := by
  refine (K_integrable.const_mul (|ε|+|C|)).mono' ?_
    (Eventually.of_forall (mask_bound ε C R))
  refine Measurable.aestronglyMeasurable (Measurable.mul ?_ K_continuous.measurable)
  exact Measurable.ite (measurableSet_le (show Measurable (fun t : ℝ => |t|) from continuous_abs.measurable) measurable_const)
    measurable_const measurable_const

theorem mask_limit (ε C : ℝ) :
    Tendsto (fun R => ∫ t, mask ε C R t) atTop (𝓝 (ε * ∫ t, K t)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => (|ε|+|C|) * K t)
  · exact Eventually.of_forall fun R => (mask_int ε C R).aestronglyMeasurable
  · exact Eventually.of_forall fun R => Eventually.of_forall (mask_bound ε C R)
  · exact K_integrable.const_mul _
  refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |t|] with R hR
  simp only [mask,if_pos hR]

theorem positive_mask (he : 0 < ε) (hd : 0 < δ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ 0 < ∫ t, mask ε C (B*δ) t := by
  have ht := (mask_limit ε C).comp (tendsto_id.atTop_mul_const hd)
  exact ((eventually_gt_atTop 0).and (ht.eventually (Ioi_mem_nhds (mul_pos he K_mass)))).exists

theorem mask_translate (g : ℝ → ℝ) (x B : ℝ) :
    (∫ t, g (B*(x-t))) = |B⁻¹| * ∫ t, g t := by
  rw [integral_sub_left_eq_self (fun u => g (B*u)) volume x,Measure.integral_comp_mul_left,
    smul_eq_mul]

end

end Counting

end Septic.Price
