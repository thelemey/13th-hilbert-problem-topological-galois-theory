import Septic.CurveIndexBoundaryValues

/-! Записка 04. §6. Квадратичная сумма по тройкам через букву 0. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}
variable [CharZero K]

set_option maxHeartbeats 1300000 in
theorem LocalSystem.StarZero (h : LocalSystem c) :
    36 * c 0 1 2 ^ 2 + 15 * c 0 2 3 ^ 2 + 27 * c 0 4 5 ^ 2 = 0 := by
  have a := h.toSignedArray
  have v := h.orbit_values
  have b := h.boundary_values
  have e := h.star 0
  simp only [starSum,sum_seven] at e
  simp (disch := decide) only [a.rep12,a.rep13,a.rep23,a.order23,v.v013,v.v015,v.v016,v.v025,v.v026,v.v035,v.v036,v.v046,v.v056,b.v014,b.v024,b.v034] at e
  linear_combination 9 * e / 2

end Septic.CurveIndex
