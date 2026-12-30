import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Записка 58. §3. Логарифмическая замена переменной от Меллина к Лапласу. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open Set

theorem exp_image : Real.exp '' Ioi 0 = Ioi 1 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact Real.one_lt_exp_iff.mpr hy
  intro hx
  exact ⟨Real.log x,Real.log_pos hx,Real.exp_log (lt_trans zero_lt_one hx)⟩

theorem exp_substitution (g : ℝ → ℂ) :
    (∫ x in Ioi (1:ℝ), g x) =
      ∫ t in Ioi (0:ℝ), (Real.exp t : ℂ) * g (Real.exp t) := by
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt Real.exp (Real.exp t) (Ioi 0) t :=
    fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    Real.exp_injective.injOn g
  rw [exp_image] at he
  simpa only [abs_of_pos (Real.exp_pos _),Complex.real_smul] using he

theorem exp_substitution_term (t : ℝ) (s z : ℂ) :
    (Real.exp t : ℂ) * (z * (Real.exp t : ℂ)^(-((s+1)+1))) =
      z / (Real.exp t : ℂ) * Complex.exp (-s * t) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_pos t).le,Real.log_exp,
    Complex.ofReal_exp,div_eq_mul_inv,← Complex.exp_neg]
  rw [mul_left_comm]
  simp only [mul_assoc,← Complex.exp_add]
  congr 2
  ring

def lap (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), (f t : ℂ) * Complex.exp (-s * t)

def scaled (a : ℕ → ℝ) (t : ℝ) := a ⌊Real.exp t⌋₊ / Real.exp t

theorem mellin_to_lap (a : ℕ → ℝ) (s : ℂ) :
    (∫ x in Ioi (1:ℝ), (a ⌊x⌋₊ : ℂ) * (x : ℂ)^(-((s+1)+1))) = lap (scaled a) s := by
  rw [exp_substitution,lap]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [scaled,Complex.ofReal_div,exp_substitution_term]

end

end Counting

end Septic.Price
