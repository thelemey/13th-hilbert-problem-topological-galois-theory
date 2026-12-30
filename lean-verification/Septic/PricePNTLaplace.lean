import Septic.PricePNTLogShift

/-! Записка 58. §3. Преобразование ограниченной функции и вычитание постоянной. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open Set
variable {f : ℝ → ℝ} {C : ℝ} {s : ℂ}

theorem measurable_scaled (a : ℕ → ℝ) : Measurable (scaled a) := by
  have ha : Measurable a := measurable_of_countable a
  unfold scaled
  fun_prop

theorem lap_integrable (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
  have he := integrableOn_exp_mul_complex_Ioi (a:=-s) (by simpa using hs) 0
  refine (he.norm.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

theorem lap_sub_one (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (hs : 0 < s.re) :
    lap (fun t => f t - 1) s = lap f s - 1 / s := by
  have he := integrableOn_exp_mul_complex_Ioi (a:=-s) (by simpa using hs) 0
  simp only [lap,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
  rw [integral_sub (lap_integrable hf hb hs) he,
    integral_exp_mul_complex_Ioi (a:=-s) (by simpa using hs)]
  simp

end

end Counting

end Septic.Price
