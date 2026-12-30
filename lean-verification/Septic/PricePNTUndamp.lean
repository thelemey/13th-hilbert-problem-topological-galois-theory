import Septic.PricePNTFubini
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Записка 58. §3. Предельный переход к мнимой оси без остаточного затухания. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section
open Set
variable {f : ℝ → ℝ} {C a B : ℝ} {F : ℂ → ℂ}

theorem translated_int (hB : 0 < B) (x : ℝ) :
    Integrable (fun t => K (B*(x-t))) :=
  (K_integrable.comp_mul_left' hB.ne').comp_sub_left x

theorem average_limit (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (hB : 0 < B) (x : ℝ) :
    Tendsto (average f B x) (𝓝[>] 0) (𝓝 (average f B x 0)) := by
  unfold average
  apply tendsto_integral_filter_of_dominated_convergence (fun t => C * K (B*(x-t)))
  · refine Eventually.of_forall fun a => ?_
    have hk := K_continuous.measurable
    apply Measurable.aestronglyMeasurable
    exact (hf.mul (by fun_prop)).mul (hk.comp (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have hu : 0 < a := ha
    have hv : 0 < t := ht
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hv.le)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (K_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) he).trans (hb t)) (K_nonneg _)
  · exact ((translated_int hB x).const_mul C).integrableOn
  exact Eventually.of_forall fun t => (show Continuous (fun a : ℝ =>
    f t * Real.exp (-a*t) * K (B*(x-t))) from by fun_prop).continuousWithinAt

theorem test_limit (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re}) (B x : ℝ) :
    Tendsto (test F B x) (𝓝[>] 0) (𝓝 (test F B x 0)) := by
  let g (a u : ℝ) := band B x u * F (argument B |a| u)
  have hc : Continuous (Function.uncurry g) := by
    have hh : Continuous (fun p : ℝ × ℝ => F (argument B |p.1| p.2)) := by
      apply hF.comp_continuous
      · unfold argument
        fun_prop
      intro p
      change 0 ≤ (argument B |p.1| p.2).re
      rw [argument_re]
      exact abs_nonneg _
    exact (show Continuous (fun p : ℝ × ℝ => band B x p.2) from by
      unfold band wave weight;fun_prop).mul hh
  have he : Continuous (fun a => test F B x |a|) := by
    unfold test
    simp_rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  have ht := he.continuousWithinAt (x:=0) (s:=Ioi 0)
  rw [ContinuousWithinAt,abs_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [abs_of_pos (show 0 < a from ha)]

theorem test_boundary (hf : Measurable f) (hb : ∀ t, |f t| ≤ C)
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (he : ∀ {s : ℂ}, 0 < s.re → lap f s = F s) (hB : 0 < B) (x : ℝ) :
    (test F B x 0).re = average f B x 0 := by
  apply tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp
    (test_limit hF B x))
  apply (average_limit hf hb hB x).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (test_eq_average hf hb (show 0 < a from ha) B x he).symm

end

end Counting

end Septic.Price
