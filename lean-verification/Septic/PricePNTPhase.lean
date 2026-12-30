import Septic.PricePNTTriangle
import Septic.PricePNTLaplace
import Mathlib.MeasureTheory.Integral.Prod

/-! Записка 58. §3. Преобразование частот и вещественная часть интеграла. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open Set

def wave (v x : ℝ) : ℂ := Complex.exp ((v*x : ℝ) * Complex.I)
def band (B x u : ℝ) : ℂ := weight u * wave (2*B*u) x
def argument (B a u : ℝ) : ℂ := a + (2*B*u : ℝ) * Complex.I

theorem wave_norm (v x : ℝ) : ‖wave v x‖ = 1 := by simp [wave,Complex.norm_exp]

theorem band_norm (B x u : ℝ) : ‖band B x u‖ = |weight u| := by
  rw [band,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem argument_re (B a u : ℝ) : (argument B a u).re = a := by
  simp [argument]

theorem band_integrable (B x : ℝ) : IntegrableOn (band B x) (Ioc 0 1) := by
  apply Continuous.integrableOn_Icc (f:=band B x) (by unfold band weight wave;fun_prop) |>.mono_set
  exact Ioc_subset_Icc_self

theorem real_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    (∫ t, f t ∂μ).re = ∫ t, (f t).re ∂μ := (integral_re hf).symm

theorem band_real (B x : ℝ) :
    (∫ u in Ioc (0:ℝ) 1, band B x u).re = K (B*x) := by
  rw [real_integral (band_integrable B x),← cosine_identity]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  simp only [band,Complex.re_ofReal_mul,wave,Complex.exp_ofReal_mul_I_re,
    show 2*B*u*x = 2*(B*x)*u by ring]

theorem translate_exp (B x a u t w : ℝ) :
    band B x u * ((w:ℂ) * Complex.exp (-(argument B a u) * t)) =
      ((w * Real.exp (-a*t) : ℝ) : ℂ) * band B (x-t) u := by
  simp only [band,wave,argument,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_sub]
  rw [mul_mul_mul_comm,mul_comm (weight u : ℂ) (w:ℂ),
    mul_mul_mul_comm (w:ℂ) (Complex.exp _) (weight u : ℂ),
    ← Complex.exp_add,← Complex.exp_add]
  congr 2
  ring

end

end Counting

end Septic.Price
