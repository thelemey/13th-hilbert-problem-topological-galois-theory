import Septic.CurveIndexFourSquares

/-! Записка 04. §6. Нулевая точка является единственным решением локальных уравнений. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}
variable [CharZero K]

def increasing : List (Pt × Pt × Pt) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]

set_option maxHeartbeats 1500000 in
theorem increasing_all : ∀ i j l : Fin 7, i < j → j < l → (i,j,l) ∈ increasing := by
  decide +kernel

omit [CharZero K] in
theorem SignedArray.zero_of_increasing (h : SignedArray c)
    (hu : ∀ a ∈ increasing, c a.1 a.2.1 a.2.2 = 0) : ∀ i j l, c i j l = 0 := by
  have he (i j l : Pt) (hi : i < j) (hj : j < l) : c i j l = 0 :=
    hu _ (increasing_all i j l hi hj)
  have hl (i j l : Pt) (hi : i < j) : c i j l = 0 := by
    rcases lt_trichotomy j l with ha|rfl|ha
    · exact he _ _ _ hi ha
    · exact h.rep23 _ _
    rcases lt_trichotomy i l with hb|rfl|hb
    · rw [h.order23 _ _ _ ha,he i l j hb ha,neg_zero]
    · exact h.rep13 _ _
    rw [h.rotate l i j,he l i j hb hi]
  intro i j l
  rcases lt_trichotomy i j with hi|rfl|hi
  · exact hl _ _ _ hi
  · exact h.rep12 _ _
  rw [h.order12 _ _ _ hi,hl j i l hi,neg_zero]

set_option maxHeartbeats 1000000 in
theorem LocalSystem.zero (h : LocalSystem c) : ∀ i j l, c i j l = 0 := by
  obtain ⟨ha,hb,hx,hy⟩ := h.four_squares
  have v := h.orbit_values
  have b := h.boundary_values
  apply h.toSignedArray.zero_of_increasing
  simp [increasing,v.v123,v.v124,v.v125,v.v126,v.v134,v.v135,v.v136,v.v145,v.v146,v.v156,v.v235,v.v236,v.v246,v.v256,v.v345,v.v346,v.v356,v.v456,v.v013,v.v015,v.v016,v.v025,v.v026,v.v035,v.v036,v.v046,v.v056,b.v234,b.v014,b.v024,b.v034,ha,hb,hx,hy]

end Septic.CurveIndex
