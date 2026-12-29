import Septic.FrobeniusCritical

/-! Записка 54. §§4–5. Симметричное уравнение и две кубики, задающие координату на факторе кривой пар. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}

def sextic (u v : R) :=
  u^6+u^5-5*u^4*v-5*u^4-4*u^3*v+3*u^3+6*u^2*v^2-2*u^2*v+3*u*v^2-6*u*v-v^3-5*v^2

def topCubic (u v : R) := u^2-u^3+(7*u-6)*v
def bottomCubic (u v : R) := u+2*u^2-3*u^3+(6*u-2)*v
def coord (u v : R) := topCubic u v / bottomCubic u v

def sumNumer (t : R) := t*(7-8*t)
def denom (t : R) := 3-6*t+2*t^2-7*t^3
def prodNumer (t : R) := t^2*(-1+3*t-t^2-6*t^3)
def cubic (t : R) := 7*t^3-5*t+2
def ordinate (y z : R) := (y-z)*denom (coord (y+z) (y*z)) / coord (y+z) (y*z)

theorem sextic_eq (y z : R) :
    Ninety.f 14 y - Ninety.f 14 z = (y-z)*sextic (y+z) (y*z) := by
  unfold Ninety.f sextic
  linear_combination (-y^6 + 2*y^5 + y^4*z - y^4 + y^3*z^2 - y^2*z^3 - y*z^4 + z^6 - 2*z^5 + z^4) * seventeen_eq_zero R

theorem on_sextic (hn : y ≠ z) (he : Ninety.f 14 y = Ninety.f 14 z) :
    sextic (y+z) (y*z) = 0 := by
  rw [← sub_eq_zero,sextic_eq] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)

theorem resultant (u v : R) :
    (7*u-6)*bottomCubic u v - (6*u-2)*topCubic u v = 2*u*(u-1)^2*(u-3) := by
  unfold topCubic bottomCubic
  linear_combination (-u^4 + 2*u^3 - u^2) * seventeen_eq_zero R

theorem coprime (t : R) :
    (5*t^2-2*t+1)*sumNumer t + (4*t+6)*denom t = 1 := by
  unfold sumNumer denom
  linear_combination (-4*t^4 + t^3 - 2*t^2 - t + 1) * seventeen_eq_zero R

theorem cubic_eq (t : R) :
    sumNumer t ^ 2 - 4*prodNumer t = t^2*cubic t := by
  unfold sumNumer prodNumer cubic
  linear_combination (t^5 + 4*t^4 - 7*t^3 + 3*t^2) * seventeen_eq_zero R

set_option maxHeartbeats 1300000 in
theorem prod_eq (t : R) :
    (7*sumNumer t-6*denom t-t*(6*sumNumer t-2*denom t))*prodNumer t =
      t*(sumNumer t*denom t^2+2*sumNumer t^2*denom t-3*sumNumer t^3) -
      (sumNumer t^2*denom t-sumNumer t^3) := by
  unfold sumNumer prodNumer denom
  linear_combination (28*t^9 - 13*t^8 - 136*t^7 + 358*t^6 - 432*t^5 + 248*t^4 - 64*t^3 + 6*t^2) * seventeen_eq_zero R

end Septic.Frobenius
