import Septic.BranchDisjoint

/-! Записка 48. Любую квадрику в левом пучке можно записать
как сумму двух квадратов с коэффициентами, заданными значениями
в двух критических точках. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {A : Form M} {x t : Label → M}
    {p q u v : M} {P Q : Row M}

def PencilRelation (P : Row M) (u v : M) := 2*P 0+(u+v)*P 1+2*u*v*P 2 = 0

theorem PencilRelation.swap (h : PencilRelation P u v) : PencilRelation P v u := by
  unfold PencilRelation at *
  linear_combination h

theorem PencilRelation.value (h : PencilRelation P u v) (w : M) :
    (u-v)^2 * quad P w = quad P u*(w-v)^2 + quad P v*(w-u)^2 := by
  unfold PencilRelation at h
  unfold quad
  linear_combination -(w-u)*(w-v)*h

theorem PencilRelation.nonzero [CharZero M] (h : PencilRelation P u v)
    (hn : u ≠ v) (hd : binaryDisc P ≠ 0) : quad P u ≠ 0 := by
  intro he
  apply hd
  refine (binary_disc_iff P).mpr (.inr ⟨u,he,?_⟩)
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  unfold PencilRelation at h
  unfold quad at he
  linear_combination 2*he - h

theorem columns_of_normal [CharZero M] (hr : determinant A = 0) (hg : GoodChart A)
    (hc : CriticalPairData (chart A) u v) : ColumnRelation A u v := by
  have he (i) : A i 2 = -(A i 0 * chart A 0 + A i 1 * chart A 1) := by
    have hn := hg.1
    unfold chart
    field_simp
    simp [rowNormal,normal,determinant] at hr ⊢
    fin_cases i <;> simp
    · ring
    · ring
    · linear_combination hr
  intro i
  rw [he,hc.product,hc.sum]
  have hu := hc.left
  have hv := hc.right
  field_simp
  ring

theorem DiagramAt.relation [CharZero M] (h : DiagramAt x t A)
    (hc : CriticalPairData (chart (transpose A)) u v) (p : M) :
    PencilRelation (leftCoeffs A p) u v := by
  have hd : determinant (transpose A) = 0 := by
    rw [← h.rank]; simp [determinant,transpose,normal]; ring
  have he := columns_of_normal hd h.left hc
  have hl := he 0
  have hr := he 1
  unfold PencilRelation leftCoeffs
  unfold transpose at hl hr
  linear_combination 2*p*hl + p^2*hr

end Septic.Diagram
