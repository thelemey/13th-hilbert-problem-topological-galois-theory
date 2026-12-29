import Septic.FrobeniusAdjoints
import Mathlib.RingTheory.Derivation.Basic

/-! Записка 54. §5. Явная первообразная регулярного дифференциала на кубике в характеристике 17. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
variable {k : Type} [Field k] [Algebra k R] (d : Derivation k R R)

def integralPoly (t : R) :=
  2*t^25 + 5*t^23 + t^22 + 11*t^21 + 3*t^20 + 16*t^19 + 5*t^18 +
  12*t^16 + 9*t^14 + 12*t^13 + 3*t^12 + 15*t^11 + 15*t^10 +
  12*t^9 + 16*t^8 + 10*t^7 + 12*t^6 + 9*t^5 + 5*t^4 + 13*t^3 + 7*t^2 + t

def primitive (t w : R) := integralPoly t / w^17

omit [CharP R 17] in
theorem derivative_numeral (n : ℕ) [n.AtLeastTwo] : d (OfNat.ofNat n) = 0 := by
  simpa only [map_ofNat] using d.map_algebraMap (OfNat.ofNat n : k)

set_option maxHeartbeats 2300000 in
theorem integral_derivative (t : R) : d (integralPoly t) = cubic t ^ 8 * d t := by
  unfold integralPoly cubic
  simp only [map_add,d.leibniz_pow,d.leibniz,smul_eq_mul,nsmul_eq_mul]
  rw [derivative_numeral d 2,
    derivative_numeral d 3,
    derivative_numeral d 5,
    derivative_numeral d 7,
    derivative_numeral d 9,
    derivative_numeral d 10,
    derivative_numeral d 11,
    derivative_numeral d 12,
    derivative_numeral d 13,
    derivative_numeral d 15,
    derivative_numeral d 16]
  norm_num
  linear_combination (-339103*t^24 + 1937755*t^22 - 775098*t^21 - 4844357*t^20 + 3875500*t^19 + 6145448*t^18 - 8304630*t^17 -
    2857190*t^16 + 9443568*t^15 - 2401000*t^14 - 5479922*t^13 + 4230208*t^12 + 766708*t^11 - 2317155*t^10 + 857382*t^9 + 357499*t^8 -
    425456*t^7 + 122486*t^6 + 27016*t^5 - 33795*t^4 + 12756*t^3 - 2633*t^2 + 302*t - 15) * d t * seventeen_eq_zero R

theorem derivative_power (w : R) : d (w^17) = 0 := by
  rw [d.leibniz_pow,nsmul_eq_mul]
  rw [(CharP.cast_eq_zero_iff R 17 17).mpr (dvd_refl _),zero_mul]

theorem exact_differential (hw : w ≠ 0) (hc : w^2 = cubic t) :
    d (primitive t w) = d t / w := by
  rw [primitive,d.leibniz_div,derivative_power,integral_derivative,← hc]
  simp only [smul_eq_mul,mul_zero,sub_zero]
  field_simp

end Septic.Frobenius
