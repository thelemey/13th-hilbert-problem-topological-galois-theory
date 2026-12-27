import Septic.SampleJacobians
import Septic.DifferentialCriterion

/-! Записка 47. Из ненулевых определителей следуют
алгебраическая независимость трёх модулей и независимость
двух модулей с любой из трёх отмеченных функций. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}

theorem independent_of_jacobian [CharZero M] {y : Row M}
    (h : determinant (jacobian d y) ≠ 0) : AlgebraicIndependent k y := by
  apply (wedge_ne_iff_independent k y).mp
  intro he
  apply h
  rw [determinant_eq]
  have hh := wedge_det d y
  rw [he,map_zero] at hh
  exact hh.symm

theorem NonzeroJacobians.independent [CharZero M] (h : NonzeroJacobians d U W z) :
    AlgebraicIndependent k (familyJ U W z) := independent_of_jacobian h.j

theorem NonzeroJacobians.marked [CharZero M] (h : NonzeroJacobians d U W z)
    (i l n : Fin 3) (hne : i ≠ l) :
    AlgebraicIndependent k ![familyJ U W z i,familyJ U W z l,familyMu U W z n] := by
  apply independent_of_jacobian (d := d)
  have he : jacobian d ![familyJ U W z i,familyJ U W z l,familyMu U W z n] =
      ![gradientRow d (familyJ U W z i),gradientRow d (familyJ U W z l),
        gradientRow d (familyMu U W z n)] := by
    funext a; fin_cases a <;> rfl
  rw [he]
  exact h.mixed i l n hne

end Septic.Diagram
