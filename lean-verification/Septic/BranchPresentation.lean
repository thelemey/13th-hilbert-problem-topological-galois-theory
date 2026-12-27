import Septic.TargetChange

/-! Записка 47. Представители диаграмм, у которых критические
значения правой стрелки равны нулю и бесконечности. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {B C : Presentation M} {x t : Label → M}
    {A U W : Form M} {z : Row M} {p q : M}

def branchPresentation (A : Form M) (p q : M) : Presentation M :=
  ⟨fun i => (leftCoeffs A p i,leftCoeffs A q i),fun j => (rightCoeffs p j,rightCoeffs q j)⟩

theorem DiagramAt.presentation [CharZero M] (h : DiagramAt x t A)
    (hc : CriticalPairData (chart A) p q) (hn : p ≠ q) :
    Scaled (branchPresentation A p q).matrix A := by
  refine ⟨-(2*p*q*(p-q)),neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero hc.left) hc.right) (sub_ne_zero.mpr hn)),?_⟩
  intro i j
  fin_cases j <;> simp [Presentation.matrix,branchPresentation,area,leftCoeffs,rightCoeffs]
  · ring
  · ring
  · linear_combination (p-q) * (h.columns hc i)

theorem DiagramAt.through (h : DiagramAt x t A) (hs : Scaled B.matrix A) :
    B.Through x t := by
  obtain ⟨a,ha,he⟩ := hs
  have hm : area (B.l 0) (B.l 1) * area (B.r 0) (B.r 1) ≠ 0 := by
    rw [← B.minor,he,he,he,he,show a * A 0 0 * (a * A 1 1) - a * A 0 1 * (a * A 1 0) =
      a^2 * rowNormal A 2 by simp [rowNormal,normal]; ring]
    exact mul_ne_zero (pow_ne_zero _ ha) h.right.1
  refine ⟨⟨0,1,left_ne_zero_of_mul hm⟩,⟨0,1,right_ne_zero_of_mul hm⟩,fun i => ?_⟩
  apply sub_eq_zero.mp
  rw [← B.equation]
  calc
    _ = a * atPair A (x i) (t i) := by simp [atPair,specialize,quad,transpose,he]; ring
    _ = 0 := by rw [h.pairs,mul_zero]

end Septic.Diagram
