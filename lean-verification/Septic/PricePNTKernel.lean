import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Записка 58. §3. Положительное интегрируемое ядро и масса около нуля. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open Real

def K (x : ℝ) := (sinc x)^2

theorem K_nonneg (x : ℝ) : 0 ≤ K x := sq_nonneg _

theorem K_continuous : Continuous K := continuous_sinc.pow 2

theorem K_le (x : ℝ) : K x ≤ 2 * (1+x^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1+x^2),mul_add,mul_one]
  have hs : K x ≤ 1 := by
    have hh := abs_sinc_le_one x
    unfold K
    nlinarith [sq_abs (sinc x),abs_nonneg (sinc x)]
  have he : K x * x^2 ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    rw [K,sinc_of_ne_zero h,← mul_pow,div_mul_cancel₀ _ h]
    nlinarith [sin_sq_add_cos_sq x,sq_nonneg (cos x)]
  linarith

theorem K_integrable : Integrable K := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' K_continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (K_nonneg x)]
  exact K_le x

theorem K_mass : 0 < ∫ x, K x :=
  integral_pos_of_integrable_nonneg_nonzero K_continuous K_integrable K_nonneg
    (show K 0 ≠ 0 by simp [K])

end

end Counting

end Septic.Price
