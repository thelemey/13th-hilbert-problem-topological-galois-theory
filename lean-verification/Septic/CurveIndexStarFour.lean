import Septic.CurveIndexBoundaryValues

/-! Записка 04. §6. Квадратичная сумма по тройкам через букву 4. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}
variable [CharZero K]

set_option maxHeartbeats 1300000 in
theorem LocalSystem.StarFour (h : LocalSystem c) :
    8 * c 0 1 2 ^ 2 + 8 * c 0 2 3 ^ 2 + 36 * c 0 4 5 ^ 2 + 36 * c 2 4 5 ^ 2 = 0 := by
  have a := h.toSignedArray
  have v := h.orbit_values
  have b := h.boundary_values
  have e := h.star 4
  simp only [starSum,sum_seven] at e
  simp (disch := decide) only [a.rep12,a.rep13,a.rep23,a.order12,a.order23,v.v046,v.v124,v.v134,v.v145,v.v146,v.v246,v.v345,v.v346,v.v456,b.v014,b.v024,b.v034,b.v234] at e
  linear_combination 9 * e / 2

end Septic.CurveIndex
