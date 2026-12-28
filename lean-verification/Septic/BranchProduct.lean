import Septic.BranchPresentation
import Septic.MarkedInvariant

/-! Записка 48, §3. Дискриминант по правой переменной есть
произведение числителя и знаменателя левой стрелки с общим
ненулевым множителем. Сравнение инвариантов по пяти значениям. -/
namespace Septic.Diagram
variable {M : Type} [Field M] [CharZero M] {A : Form M} {x t : Label → M}
    {p q : M} {P Q : Quartic M}

theorem DiagramAt.discriminant_product (h : DiagramAt x t A)
    (hc : CriticalPairData (chart A) p q) (hn : p ≠ q) :
    ∃ r : M, r ≠ 0 ∧ ∀ w, quarticAt (branchQuartic A) w =
      r * (quad (leftCoeffs A p) w * quad (leftCoeffs A q) w) := by
  obtain ⟨k,hk,he⟩ := h.presentation hc hn
  refine ⟨4*(p-q)^2/k^2,div_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (sub_ne_zero.mpr hn))) (pow_ne_zero _ hk),fun w => ?_⟩
  have e (j) : k * specialize A w j =
      quad (leftCoeffs A p) w * rightCoeffs q j -
      quad (leftCoeffs A q) w * rightCoeffs p j := by
    simp only [Presentation.matrix,branchPresentation,area,specialize,transpose,quad] at he ⊢
    linear_combination -(he 0 j) - w*(he 1 j) - w^2*(he 2 j)
  rw [quartic_discriminant,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hk),
    show (specialize A w 1^2-4*specialize A w 0*specialize A w 2)*k^2 =
      (k*specialize A w 1)^2-4*(k*specialize A w 0)*(k*specialize A w 2) by ring,
    e,e,e]
  simp [rightCoeffs]
  ring

theorem quartic_scalar_of_values {r : M}
    (h : ∀ w, quarticAt P w = r*quarticAt Q w) (i : Fin 5) : P i = r * Q i := by
  unfold quarticAt at h
  fin_cases i
  · simpa using h 0
  · change P 1 = r * Q 1
    linear_combination (2/3)*h 1 - (2/3)*h (-1) - (1/12)*h 2 + (1/12)*h (-2)
  · change P 2 = r * Q 2
    linear_combination (2/3)*h 1 + (2/3)*h (-1) - (1/24)*h 2 - (1/24)*h (-2) - (5/4)*h 0
  · change P 3 = r * Q 3
    linear_combination (1/12)*h 2 - (1/12)*h (-2) - (1/6)*h 1 + (1/6)*h (-1)
  · change P 4 = r * Q 4
    linear_combination (1/24)*h 2 + (1/24)*h (-2) - (1/6)*h 1 - (1/6)*h (-1) + (1/4)*h 0

end Septic.Diagram
