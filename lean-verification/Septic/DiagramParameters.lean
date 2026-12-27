import Septic.RegularPencil

/-! Записка 47, лемма 4. Одна диаграмма с нормировкой A₂₁ = 1
восстанавливается по пяти коэффициентам и двум координатам нормали.
Уравнения в правых координатах не обращаются в тождества. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {A B U W : Form M} {x T : Label → M} {z : Row M}

def parameters (A : Form M) : Label → M :=
  ![A 0 0,A 1 0,A 2 0,A 0 1,A 1 1,chart A 1,chart A 0]

structure DiagramAt (x T : Label → M) (A : Form M) : Prop where
  fixed : A 2 1 = 1
  rank : determinant A = 0
  left : GoodChart (transpose A)
  right : GoodChart A
  pairs : ∀ i, atPair A (x i) (T i) = 0
  different : ∀ i l, i ≠ l → separatesPair A (T i) (T l) ≠ 0

theorem RegularPencil.diagram (h : RegularPencil x T U W z) (i : Fin 3) :
    DiagramAt x T (member U W (z i)) := by
  refine ⟨?_,(h.branches _).mpr ⟨i,rfl⟩,(h.charts i).2,(h.charts i).1,?_,h.values i⟩
  · rw [member,h.left.first,h.right.first,mul_zero,add_zero]
  · intro l
    rw [atPair_member,h.left.points,h.right.points,mul_zero,add_zero]

theorem DiagramAt.last (h : DiagramAt x T A) (i : Fin 3) :
    A i 2 = -(A i 0 * chart A 0 + A i 1 * chart A 1) := by
  have hn := h.right.1
  unfold chart
  field_simp
  have hd := h.rank
  simp [rowNormal,normal,determinant] at hd ⊢
  fin_cases i <;> simp
  · ring
  · ring
  · linear_combination hd

theorem DiagramAt.nontrivial (h : DiagramAt x T A) (u : M) :
    specialize A u 0 ≠ 0 ∨ specialize A u 1 ≠ 0 := by
  by_contra! hh
  have hd := h.left.2
  obtain ⟨h₁,h₂⟩ := common_quad (transpose A 0) (transpose A 1) hh.1 hh.2
  apply hd
  unfold rowNormal
  rw [← h₁,← h₂]
  ring

theorem DiagramAt.specialized (h : DiagramAt x T A) (u : M) :
    specialize A u 2 = -(specialize A u 0 * chart A 0 + specialize A u 1 * chart A 1) := by
  unfold specialize quad transpose
  simp only [h.last]
  ring

end Septic.Diagram
