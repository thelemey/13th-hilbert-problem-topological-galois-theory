import Septic.FrobeniusSlope
import Septic.FrobeniusPencil

/-! Записка 54. §5. Якобиан замены координат на секстике. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
variable {k : Type} [Field k] [Algebra k R] (d : Derivation k R R)
variable {s : R}

def au (u v : R) := 1+4*u-9*u^2+6*v
def av (u : R) := 6*u-2
def bu (u v : R) := 2*u-3*u^2+7*v
def bv (u : R) := 7*u-6

omit [CharP R 17] in
theorem top_derivative (u v : R) :
    d (topCubic u v) = bu u v * d u + bv u * d v := by
  unfold topCubic bu bv
  simp only [map_add,map_sub,d.leibniz_pow,d.leibniz,smul_eq_mul,nsmul_eq_mul]
  rw [derivative_numeral d 7,derivative_numeral d 6]
  norm_num
  ring

omit [CharP R 17] in
theorem bottom_derivative (u v : R) :
    d (bottomCubic u v) = au u v * d u + av u * d v := by
  unfold bottomCubic au av
  simp only [map_add,map_sub,d.leibniz_pow,d.leibniz,smul_eq_mul,nsmul_eq_mul]
  rw [derivative_numeral d 6,derivative_numeral d 2,derivative_numeral d 3]
  norm_num
  ring

def jac (u v : R) :=
  (bu u v * gv u v - bv u * gu u v)*bottomCubic u v -
    (au u v * gv u v - av u * gu u v)*topCubic u v

set_option maxHeartbeats 3200000 in
theorem jac_eq (he : sextic u v = 0) :
    jac u v = 4*homogeneous (bottomCubic u v) (topCubic u v) := by
  unfold jac bu bv au av gu gv homogeneous bottomCubic topCubic
  unfold sextic at he
  linear_combination (7*u^3-u^2-u-2*v-5) * he +
    (11*u^9 - 12*u^8 + 13*u^7*v - 31*u^7 - 119*u^6*v + 51*u^6 - 282*u^5*v^2 + 169*u^5*v - 13*u^5 + 795*u^4*v^2 - 41*u^4*v - 9*u^4 + 625*u^3*v^3 - 710*u^3*v^2 + 3*u^3 - 1533*u^2*v^3 + 186*u^2*v^2 - 16*u^2*v + 1261*u*v^3 - 8*u*v^2 - 6*u*v - 4*v^4 - 365*v^3 - 5*v^2) * seventeen_eq_zero R

omit [CharP R 17] in
theorem jac_diff {E r : R} (ha : bottomCubic u v ≠ 0)
    (hu : E * d u = -gv u v * r) (hv : E * d v = gu u v * r) :
    E * d (coord u v) * bottomCubic u v ^ 2 = -jac u v * r := by
  have hh := congrArg d (show coord u v * bottomCubic u v = topCubic u v from
    div_mul_cancel₀ _ ha)
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,bottom_derivative,top_derivative] at hh
  have hm : coord u v * bottomCubic u v = topCubic u v := div_mul_cancel₀ _ ha
  unfold jac
  linear_combination E*bottomCubic u v*hh - E*(au u v*d u+av u*d v)*hm +
    (bottomCubic u v*bu u v-topCubic u v*au u v)*hu +
    (bottomCubic u v*bv u-topCubic u v*av u)*hv

end Septic.Frobenius
