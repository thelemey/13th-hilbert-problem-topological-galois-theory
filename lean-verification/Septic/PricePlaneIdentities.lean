import Septic.PricePlaneForm
import Mathlib.Tactic.LinearCombination

/-! Записка 58. §§3–4. Полиномиальные сертификаты для коники и квартики. -/
namespace Septic.Price
open Module
namespace Plane
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t c : k}

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable [CharZero M]

theorem conic_transform {t : M} (h : t^2 = 1+t) (x y z : M) :
    form 1 (0:M) ((-x+t*y+(-1+t)*z)/2) ((t*x+(-1+t)*y+z)/2)
      (((-1+t)*x+y-t*z)/2) = form 1 0 x y z := by
  unfold form
  linear_combination (2*x^2 + 2*x*y - 2*x*z + 2*y^2 + 2*y*z + 2*z^2) / 4 * h

theorem quartic_transform {t : M} (h : t^2 = -2 - t) (x y z : M) :
    form 2 (3*(-1-t)) (((-1-t)*y+(-1-t)*z)/2) ((t*x-y+z)/2)
      ((t*x+y-z)/2) = form 2 (3*(-1-t)) x y z := by
  unfold form
  linear_combination (-3*x^4*t^3 + 2*x^4*t^2 + 4*x^4*t - 8*x^4 - 6*x^2*y^2*t^3 - 12*x^2*y^2*t^2 + 12*x^2*y^2*t
    + 24*x^2*y^2 - 12*x^2*y*z*t^3 - 24*x^2*y*z*t^2 - 6*x^2*z^2*t^3 - 12*x^2*z^2*t^2
    + 12*x^2*z^2*t + 24*x^2*z^2 + y^4*t^2 - 3*y^4*t - 11*y^4 + 4*y^3*z*t^2 + 12*y^3*z*t
    + 4*y^3*z + 6*y^2*z^2*t^2 + 30*y^2*z^2*t + 30*y^2*z^2 + 4*y*z^3*t^2 + 12*y*z^3*t
    + 4*y*z^3 + z^4*t^2 - 3*z^4*t - 11*z^4) / 16 * h

end Plane

end Septic.Price
