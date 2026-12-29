import Septic.ShortEquation
import Septic.SixPoleRelation

/-! Записка 50. Получение короткого уравнения на произвольном поле кривой рода один. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

variable [IsAlgClosed F] [CharZero F] [CharZero M]

theorem genus_one_equation (h : CurveField F M) (hg : gapGenus F M = 1)
    (hv : CurvePlace F v) :
    ∃ (X Y : M) (A B : F), SinglePole F v 2 X ∧
      Y^2 = X^3+algebraMap F M A*X+algebraMap F M B := by
  obtain ⟨x,y,hx,hy⟩ := two_three h hg hv
  have hx₂ : SinglePole F v 4 (x^2) := by simpa [sq] using Diagram.pole_product hx hx
  have hx₃ : SinglePole F v 6 (x^3) := by
    simpa only [show x^3 = x^2*x by ring] using Diagram.pole_product hx₂ hx
  have hy₂ : SinglePole F v 6 (y^2) := by simpa [sq] using Diagram.pole_product hy hy
  let u := ![(1:M),x,y,x^2,x*y]
  let b := ![(0:ℕ),2,3,4,5]
  have hu (i : Fin 5) : SinglePole F v (b i) (u i) := by
    fin_cases i
    · exact pole_zero _ _
    · exact hx
    · exact hy
    · exact hx₂
    · exact Diagram.pole_product hx hy
  have hi : Function.Injective b := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a,c,ha,he⟩ := six_relation h (by omega) hv hx₃ hy₂ hu
    (by intro i; fin_cases i <;> decide) hi
  refine complete_square (x := x) (y := y) (b := c 3) (c := c 1) (d := c 0)
    (e := c 4) (f := c 2) hv hx ha ?_
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Algebra.smul_def] at he
  let j := algebraMap F M
  change y^2 = j a*x^3 + (j (c 0)*1 + (j (c 1)*x + (j (c 2)*y +
    (j (c 3)*x^2 + (j (c 4)*(x*y) + 0))))) at he
  dsimp only [j] at he ⊢
  linear_combination he

end Septic.Descent
