import Septic.PricePNTKernel

/-! Записка 58. §3. Квадрат sinc как интеграл косинусов с треугольным весом. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open Real intervalIntegral

def weight (u : ℝ) := 2*(1-u)

def primitive (y u : ℝ) := (1-u)*y*sin (y*u) - cos (y*u)

theorem primitive_deriv (y u : ℝ) :
    HasDerivAt (primitive y) ((1-u)*cos (y*u)*y^2) u := by
  have ht := (hasDerivAt_id' u).const_mul y
  have hu := ((hasDerivAt_id' u).const_sub 1).mul_const y
  convert (hu.mul ht.sin).sub ht.cos using 1
  ring

theorem weighted_cos (y : ℝ) :
    (∫ u in (0:ℝ)..1, weight u * cos (y*u)) * y^2 = 2 * (1 - cos y) := by
  have h : (∫ u in (0:ℝ)..1, (1-u)*cos (y*u)*y^2) = primitive y 1 - primitive y 0 := by
    apply integral_eq_sub_of_hasDerivAt (fun u _ => primitive_deriv y u)
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_mul_const] at h
  simp [primitive] at h
  simp only [weight,mul_assoc,intervalIntegral.integral_const_mul]
  rw [h]
  ring

theorem cosine_identity (x : ℝ) :
    (∫ u in Set.Ioc (0:ℝ) 1, weight u * cos (2*x*u)) = K x := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  by_cases hx : x = 0
  · subst x
    simp only [K,sinc_zero,weight,mul_zero,zero_mul,cos_zero,mul_one,one_pow]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (show IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 from
        continuous_const.intervalIntegrable _ _)
      (show IntervalIntegrable (fun x : ℝ => x) volume 0 1 from continuous_id.intervalIntegrable _ _)]
    norm_num
  have h := weighted_cos (2*x)
  rw [cos_two_mul] at h
  rw [K,sinc_of_ne_zero hx,div_pow,eq_div_iff (pow_ne_zero 2 hx)]
  nlinarith [sin_sq_add_cos_sq x]

end

end Counting

end Septic.Price
