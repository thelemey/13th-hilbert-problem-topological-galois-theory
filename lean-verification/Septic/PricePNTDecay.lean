import Septic.PricePNTUndamp
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Записка 58. §3. Исчезновение средних при фиксированной полосе частот. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section
open Set
variable {f : ℝ → ℝ} {C a B : ℝ} {F : ℂ → ℂ}

open scoped FourierTransform Real

theorem test_decay (F : ℂ → ℂ) (hB : 0 < B) :
    Tendsto (fun x => test F B x 0) atTop (𝓝 0) := by
  let g : ℝ → ℂ := (Ioc (0:ℝ) 1).indicator (fun u => weight u * F (argument B 0 u))
  have ha : Tendsto (fun x => B*x/π) atTop atTop :=
    (tendsto_id.const_mul_atTop hB).atTop_div_const Real.pi_pos
  have hh : Tendsto (fun x => -(B*x/π)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp ha).mono_right atBot_le_cocompact
  apply ((Real.zero_at_infty_fourierIntegral g).comp hh).congr'
  refine Eventually.of_forall fun x => ?_
  change 𝓕 g (-(B*x/π)) = test F B x 0
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,test,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  have hi : -2 * π * u * -(B*x/π) = 2*B*u*x := by field_simp;ring
  by_cases hu : u ∈ Ioc (0:ℝ) 1
  · simp only [smul_eq_mul,g,indicator_of_mem hu,hi,band,wave]
    ring
  simp only [g,indicator_of_notMem hu,smul_zero]

theorem average_decay (hf : Measurable f) (hb : ∀ t, |f t| ≤ C)
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (he : ∀ {s : ℂ}, 0 < s.re → lap f s = F s) (hB : 0 < B) :
    Tendsto (fun x => average f B x 0) atTop (𝓝 0) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (test_decay F hB)
  simp only [Complex.zero_re,Function.comp_def,test_boundary hf hb hF he hB] at ht
  exact ht

end

end Counting

end Septic.Price
