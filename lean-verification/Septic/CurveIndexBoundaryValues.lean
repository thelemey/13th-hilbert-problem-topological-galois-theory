import Septic.CurveIndexOrbitValues

/-! Записка 04. §6. Вычисление четырёх оставшихся линейных уравнений. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}
variable [CharZero K]

structure BoundaryValues (c : Array3 K) : Prop where
  v014 : c 0 1 4 = (-c 0 1 2 + -c 0 1 2) / 3
  v024 : c 0 2 4 = (c 0 1 2 + -c 0 2 3) / 3
  v034 : c 0 3 4 = (c 0 1 2 + c 0 2 3) / 3
  v234 : c 2 3 4 = (-c 0 2 3 + -c 0 2 3) / 3

theorem LocalSystem.boundary_values (h : LocalSystem c) : BoundaryValues c := by
  have a := h.toSignedArray
  have v := h.orbit_values
  refine ⟨?_,?_,?_,?_⟩
  · have e := h.boundary 0 1
    rw [sum_seven] at e
    simp (disch := decide) only [a.rep12,a.rep13,a.order12,a.order23,v.v013,v.v015,v.v016] at e
    linear_combination e / 3
  · have e := h.boundary 0 2
    rw [sum_seven] at e
    simp (disch := decide) only [a.rep12,a.rep13,a.order12,a.order23,v.v025,v.v026] at e
    linear_combination e / 3
  · have e := h.boundary 0 3
    rw [sum_seven] at e
    simp (disch := decide) only [a.rep12,a.rep13,a.order12,a.order23,v.v013,v.v035,v.v036] at e
    linear_combination e / 3
  · have e := h.boundary 2 3
    rw [sum_seven] at e
    simp (disch := decide) only [a.rep12,a.rep13,a.order12,a.order23,v.v123,v.v235,v.v236] at e
    linear_combination e / 3

end Septic.CurveIndex
