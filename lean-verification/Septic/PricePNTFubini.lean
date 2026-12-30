import Septic.PricePNTPhase

/-! Записка 58. §3. Перестановка интегралов при положительном затухании. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section
open Set
variable {f : ℝ → ℝ} {C a B : ℝ} {F : ℂ → ℂ}

def pair (f : ℝ → ℝ) (B x a u t : ℝ) : ℂ :=
  band B x u * ((f t : ℂ) * Complex.exp (-(argument B a u) * t))

def average (f : ℝ → ℝ) (B x a : ℝ) :=
  ∫ t in Ioi (0:ℝ), f t * Real.exp (-a*t) * K (B*(x-t))

def test (F : ℂ → ℂ) (B x a : ℝ) :=
  ∫ u in Ioc (0:ℝ) 1, band B x u * F (argument B a u)

theorem pair_int (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (ha : 0 < a) (B x : ℝ) :
    Integrable (Function.uncurry (pair f B x a))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have he := lap_integrable hf hb (show 0 < (a:ℂ).re from ha)
  have hh := (band_integrable B x).norm.mul_prod he.norm
  refine hh.mono' ?_ (Eventually.of_forall fun p => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry pair band wave weight argument
    fun_prop
  simp only [Function.uncurry,pair,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,argument_re]
  exact le_rfl

theorem pair_real (f : ℝ → ℝ) (B x a t : ℝ) :
    (∫ u in Ioc (0:ℝ) 1, pair f B x a u t).re =
      f t * Real.exp (-a*t) * K (B*(x-t)) := by
  simp only [pair,translate_exp]
  rw [integral_const_mul,Complex.re_ofReal_mul,band_real]

theorem test_eq_average (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (ha : 0 < a) (B x : ℝ)
    (he : ∀ {s : ℂ}, 0 < s.re → lap f s = F s) :
    (test F B x a).re = average f B x a := by
  have hi := pair_int hf hb ha B x
  have hh : test F B x a =
      ∫ u in Ioc (0:ℝ) 1, ∫ t in Ioi (0:ℝ), pair f B x a u t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u _
    have hs : 0 < (argument B a u).re := by rwa [argument_re]
    simp only [← he hs,lap,pair,integral_const_mul]
  rw [hh,integral_integral_swap hi]
  have hm : IntegrableOn (fun t => ∫ u in Ioc (0:ℝ) 1, pair f B x a u t) (Ioi (0:ℝ)) :=
    hi.integral_prod_right
  rw [real_integral hm,average]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => pair_real _ _ _ _ _

end

end Counting

end Septic.Price
