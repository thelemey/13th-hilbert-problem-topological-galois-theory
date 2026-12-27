import Septic.RegularPencil

/-! Записка 47, лемма 5. Независимые строки и попарные
векторные произведения не могут все лежать в одной плоскости. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {A : Form M} {w : Row M}

def pairing (v w : Row M) : M := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

def minors (A : Form M) : Form M :=
  ![normal (A 1) (A 2),normal (A 2) (A 0),normal (A 0) (A 1)]

theorem det_minors (A : Form M) : determinant (minors A) = determinant A ^ 2 := by
  simp [minors,determinant,normal]
  ring

theorem some_pairing (h : determinant A ≠ 0) (hw : w ≠ 0) : ∃ i, pairing w (A i) ≠ 0 := by
  by_contra! hh
  rw [determinant_eq] at h
  apply hw
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.of A).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr h))
  rw [Matrix.mulVec_zero]
  funext i
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,pairing,mul_comm,add_assoc] using hh i

theorem some_normal (h : determinant A ≠ 0) (hw : w ≠ 0) :
    ∃ i l : Fin 3, i ≠ l ∧ pairing w (normal (A i) (A l)) ≠ 0 := by
  obtain ⟨i,hi⟩ := some_pairing (A := minors A) (by rw [det_minors]; exact pow_ne_zero _ h) hw
  fin_cases i
  · exact ⟨1,2,by decide,hi⟩
  · exact ⟨2,0,by decide,hi⟩
  · exact ⟨0,1,by decide,hi⟩

theorem pairing_swap (w u v : Row M) :
    pairing w (normal v u) = -pairing w (normal u v) := by
  simp [pairing,normal]
  ring

end Septic.Diagram
