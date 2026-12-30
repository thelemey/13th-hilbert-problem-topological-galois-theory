import Septic.CurveIndexBoundaryValues

/-! Записка 04. §6. Сумма по плоскости Фано после обмена букв 0 и 4. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}
variable [CharZero K]

set_option maxHeartbeats 1300000 in
theorem LocalSystem.OtherPlane (h : LocalSystem c) :
    8 * c 0 1 2 ^ 2 + 8 * c 0 2 3 ^ 2 = 0 := by
  have a := h.toSignedArray
  have v := h.orbit_values
  have b := h.boundary_values
  have e := h.fano (plane (swap 0 4))
  simp only [planeSum,sum_seven] at e
  change (c 0 0 0 ^ 2 + c 0 1 6 ^ 2 + c 0 2 5 ^ 2 + c 0 3 4 ^ 2 + c 0 4 3 ^ 2 + c 0 5 2 ^ 2 + c 0 6 1 ^ 2) +
    (c 1 0 6 ^ 2 + c 1 1 1 ^ 2 + c 1 2 4 ^ 2 + c 1 3 5 ^ 2 + c 1 4 2 ^ 2 + c 1 5 3 ^ 2 + c 1 6 0 ^ 2) +
    (c 2 0 5 ^ 2 + c 2 1 4 ^ 2 + c 2 2 2 ^ 2 + c 2 3 6 ^ 2 + c 2 4 1 ^ 2 + c 2 5 0 ^ 2 + c 2 6 3 ^ 2) +
    (c 3 0 4 ^ 2 + c 3 1 5 ^ 2 + c 3 2 6 ^ 2 + c 3 3 3 ^ 2 + c 3 4 0 ^ 2 + c 3 5 1 ^ 2 + c 3 6 2 ^ 2) +
    (c 4 0 3 ^ 2 + c 4 1 2 ^ 2 + c 4 2 1 ^ 2 + c 4 3 0 ^ 2 + c 4 4 4 ^ 2 + c 4 5 6 ^ 2 + c 4 6 5 ^ 2) +
    (c 5 0 2 ^ 2 + c 5 1 3 ^ 2 + c 5 2 0 ^ 2 + c 5 3 1 ^ 2 + c 5 4 6 ^ 2 + c 5 5 5 ^ 2 + c 5 6 4 ^ 2) +
    (c 6 0 1 ^ 2 + c 6 1 0 ^ 2 + c 6 2 3 ^ 2 + c 6 3 2 ^ 2 + c 6 4 5 ^ 2 + c 6 5 4 ^ 2 + c 6 6 6 ^ 2) = 0 at e
  simp (disch := decide) only [a.rep12,a.order12,a.order23,v.v124,v.v456,v.v135,v.v016,v.v236,v.v025,b.v034,b.v024,b.v014,b.v234] at e
  linear_combination 9 * e / 6

end Septic.CurveIndex
