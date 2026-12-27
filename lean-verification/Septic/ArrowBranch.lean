import Septic.BinaryFiber
import Septic.ArrowDegree

/-! Записка 47. Слои левой стрелки над нулём и бесконечностью
не ветвятся. Аргумент охватывает бесконечную точку источника. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {A : Form M} {x t : Label → M} {p q : M}

def ColumnRelation (A : Form M) (p q : M) :=
  ∀ i, 2 * A i 0 + (p+q) * A i 1 + 2*p*q*A i 2 = 0

def leftCoeffs (A : Form M) (p : M) : Row M := fun i => 2*p*A i 0 + p^2*A i 1

theorem DiagramAt.columns [CharZero M] (h : DiagramAt x t A)
    (hc : CriticalPairData (chart A) p q) : ColumnRelation A p q := by
  intro i
  rw [h.last,hc.product,hc.sum]
  have hp := hc.left
  have hq := hc.right
  field_simp
  ring

theorem ColumnRelation.swap (h : ColumnRelation A p q) : ColumnRelation A q p := by
  intro i
  linear_combination h i

theorem ColumnRelation.flip (h : ColumnRelation A p q) : ColumnRelation (flipX A) p q := by
  intro i
  fin_cases i
  · exact h 2
  · exact h 1
  · exact h 0

theorem ColumnRelation.vertical (h : ColumnRelation A p q) (hn : p-q ≠ 0) (x : M)
    (he : atPair A x p = 0) : alongT A x p = 0 := by
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  simp only [atPair,alongT,specialize,quad,transpose] at he ⊢
  linear_combination 2*he - h 0 - x*h 1 - x^2*h 2

theorem ColumnRelation.scale (h : ColumnRelation A p q) (i : Fin 3) :
    2*p*q*horizontalFiber A p i = (q-p)*leftCoeffs A p i := by
  unfold horizontalFiber leftCoeffs quad
  linear_combination p^2*h i

theorem ColumnRelation.unramified [CharZero M] (h : ColumnRelation A p q)
    (hs : SmoothDiagram A) (hn : p-q ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    binaryDisc (leftCoeffs A p) ≠ 0 := by
  have hh := fiber_smooth hs (h.vertical hn) (h.flip.vertical hn 0)
  have he : (2*p*q)^2 * binaryDisc (horizontalFiber A p) = (q-p)^2 * binaryDisc (leftCoeffs A p) := by
    unfold binaryDisc
    linear_combination
      (2*p*q*horizontalFiber A p 1 + (q-p)*leftCoeffs A p 1)*h.scale 1 -
      4*(2*p*q*horizontalFiber A p 2)*h.scale 0 - 4*((q-p)*leftCoeffs A p 0)*h.scale 2
  intro hz
  rw [hz,mul_zero] at he
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero hp) hq)) hh he

end Septic.Diagram
