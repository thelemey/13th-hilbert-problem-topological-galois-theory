import Septic.CurveIndexStarFour
import Septic.CurveIndexStarZero
import Septic.CurveIndexBasePlane
import Septic.CurveIndexOtherPlane

/-! Записка 04. §6. Две суммы по буквам и две по плоскостям исключают ненулевую точку. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}
variable [CharZero K]

theorem LocalSystem.four_squares (h : LocalSystem c) :
    c 0 1 2 = 0 ∧ c 0 2 3 = 0 ∧ c 0 4 5 = 0 ∧ c 2 4 5 = 0 := by
  have hs : c 0 1 2 ^ 2 + c 0 2 3 ^ 2 = 0 := by
    linear_combination h.OtherPlane / 8
  have ht : c 0 4 5 ^ 2 + c 2 4 5 ^ 2 = 0 := by
    linear_combination (h.StarFour - h.OtherPlane) / 36
  have ha : c 0 1 2 ^ 2 = 0 := by
    linear_combination (h.StarZero - 3*h.BasePlane + 27*ht + 3*hs) / 6
  have hb : c 0 2 3 ^ 2 = 0 := by linear_combination hs - ha
  have hx : c 0 4 5 ^ 2 = 0 := by linear_combination (h.StarZero - 36*ha - 15*hb) / 27
  have hy : c 2 4 5 ^ 2 = 0 := by linear_combination ht - hx
  exact ⟨sq_eq_zero_iff.mp ha,sq_eq_zero_iff.mp hb,
    sq_eq_zero_iff.mp hx,sq_eq_zero_iff.mp hy⟩

end Septic.CurveIndex
