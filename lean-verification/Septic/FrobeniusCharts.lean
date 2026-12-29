import Septic.FrobeniusPrimitive

/-! Записка 54. §5. Формулы Безу для двух карт кубики и переход между ними. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
variable {k : Type} [Field k] [Algebra k R] (d : Derivation k R R)

def revCubic (t : R) := 7*t - 5*t^3 + 2*t^4

theorem bezout (t : R) :
    (t+4)*cubic t + (-6*t^2-7*t-2)*(21*t^2-5) = 1 := by
  unfold cubic
  linear_combination (-7*t^4-7*t^3-t^2+t+1)*seventeen_eq_zero R

theorem rev_bezout (t : R) :
    (-5*t^2-4*t+5)*revCubic t + (-3*t^3+5*t^2-5*t+5)*(7-15*t^2+8*t^3) = 1 := by
  unfold revCubic
  linear_combination (-2*t^6+6*t^5-5*t^4+2*t^3-4*t^2+2)*seventeen_eq_zero R

omit [CharP R 17] in
theorem cubic_derivative (hc : w^2 = cubic t) : 2*w*d w = (21*t^2-5)*d t := by
  have hh := congrArg d hc
  unfold cubic at hh
  simp only [map_add,map_sub,d.leibniz_pow,d.leibniz,smul_eq_mul,nsmul_eq_mul] at hh
  rw [derivative_numeral d 7,derivative_numeral d 5,derivative_numeral d 2] at hh
  norm_num at hh
  linear_combination hh

omit [CharP R 17] in
theorem rev_derivative (hc : w^2 = revCubic t) : 2*w*d w = (7-15*t^2+8*t^3)*d t := by
  have hh := congrArg d hc
  unfold revCubic at hh
  simp only [map_add,map_sub,d.leibniz_pow,d.leibniz,smul_eq_mul,nsmul_eq_mul] at hh
  rw [derivative_numeral d 7,derivative_numeral d 5,derivative_numeral d 2] at hh
  norm_num at hh
  linear_combination hh

omit [CharP R 17] in
theorem rev_pair (hc : w^2 = cubic t) (ht : t ≠ 0) : (w/t^2)^2 = revCubic t⁻¹ := by
  rw [div_pow,hc,cubic,revCubic]
  field_simp

omit [CharP R 17] in
theorem rev_form (ht : t ≠ 0) (hw : w ≠ 0) : d t⁻¹ / (w/t^2) = -(d t / w) := by
  rw [d.leibniz_inv,smul_eq_mul]
  field_simp

end Septic.Frobenius
