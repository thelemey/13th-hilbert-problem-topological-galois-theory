import Septic.PricePNTUndamp
import Septic.PricePNTMask

/-! Записка 58. §3. Отклонение одного знака на интервале видно в усреднении. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section
open Set
variable {f : ℝ → ℝ} {a B C δ ε x y : ℝ}

theorem mask_compare (hb : ∀ t, |f t| ≤ C) (hB : 0 < B) (hx : δ < x)
    (hs : |a| = 1) (hn : ∀ t, |x-t| ≤ δ → ε ≤ a * f t) (t : ℝ) :
    mask ε C (B*δ) (B*(x-t)) ≤ a * (Ioi (0:ℝ)).indicator
      (fun z => f z * K (B*(x-z))) t := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb t)
  unfold mask
  simp only [abs_mul,abs_of_pos hB,mul_le_mul_iff_right₀ hB]
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (K_nonneg _)
    split
    · exact hn t ‹_›
    have hu : |a * f t| ≤ C := by rw [abs_mul,hs,one_mul];exact hb t
    exact (abs_le.mp hu).1
  have hh : ¬|x-t| ≤ δ := by linarith [le_abs_self (x-t)]
  rw [if_neg hh,indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (K_nonneg _)

theorem detect (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (hB : 0 < B) (hx : δ < x)
    (hs : |a| = 1) (hn : ∀ t, |x-t| ≤ δ → ε ≤ a * f t) :
    |B⁻¹| * (∫ t, mask ε C (B*δ) t) ≤ |average f B x 0| := by
  have hi : Integrable (fun t => f t * K (B*(x-t))) := by
    refine ((translated_int hB x).const_mul C).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact hf.aestronglyMeasurable.mul (translated_int hB x).aestronglyMeasurable
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (K_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb t) (K_nonneg _)
  have he := integral_mono (((mask_int ε C (B*δ)).comp_mul_left' hB.ne').comp_sub_left x)
    ((hi.indicator measurableSet_Ioi).const_mul a) (mask_compare hb hB hx hs hn)
  rw [mask_translate,integral_const_mul,integral_indicator measurableSet_Ioi] at he
  refine he.trans ?_
  simp only [average,neg_zero,zero_mul,Real.exp_zero,mul_one]
  exact (le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul])

theorem no_persistent_error (hf : Measurable f) (hb : ∀ t, |f t| ≤ C)
    (hd : ∀ B : ℝ, 0 < B → Tendsto (fun x => average f B x 0) atTop (𝓝 0))
    (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ a : ℝ, |a| = 1 → ¬∀ t, |x-t| ≤ δ → ε ≤ a * f t := by
  obtain ⟨B,hB,hp⟩ := positive_mask he hδ C
  have h := (hd B hB).abs
  rw [abs_zero] at h
  have hg := mul_pos (abs_pos.mpr (inv_ne_zero hB.ne')) hp
  filter_upwards [eventually_gt_atTop δ,h.eventually (Iio_mem_nhds hg)] with x hx hw
  intro a ha hn
  exact (detect hf hb hB hx ha hn).not_gt hw

end

end Counting

end Septic.Price
