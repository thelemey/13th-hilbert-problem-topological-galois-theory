import Septic.ArrowIdentity

/-! Записка 47. Степень обеих стрелок равна двум и после
сокращения. Проверены знаменатели на всех семи парах. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M}
    {x t : Label → M} {D : IntermediateField k M} {A U W : Form M} {z : Row M}
open Polynomial

theorem arrow_lead (h : DiagramAt x t A) (p : M) :
    (arrowFactor A p).coeff 2 = 2*p*A 2 0 + p^2 := by
  rw [arrowFactor,coeff_add,coeff_C_mul,coeff_C_mul]
  simp [columnPolynomial,coeff_C_mul,coeff_X_pow,h.fixed]

theorem arrow_max (h : DiagramAt x t A) (hc : CriticalPairData (chart A) p q)
    (hn : p-q ≠ 0) : max (arrowFactor A p).natDegree (arrowFactor A q).natDegree = 2 := by
  apply le_antisymm (max_le (arrow_degree _ _) (arrow_degree _ _))
  by_contra! hh
  have hp := coeff_eq_zero_of_natDegree_lt (max_lt_iff.mp hh).1
  have hq := coeff_eq_zero_of_natDegree_lt (max_lt_iff.mp hh).2
  rw [arrow_lead h] at hp hq
  apply mul_ne_zero (mul_ne_zero hc.left hc.right) hn
  linear_combination q*hp - p*hq

theorem arrow_coprime [CharZero M] [IsAlgClosed M] (h : DiagramAt x t A)
    (hc : CriticalPairData (chart A) p q) (hn : p-q ≠ 0) :
    IsCoprime (arrowFactor A p) (arrowFactor A q) := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed M M _ _).mpr
  intro r
  exact or_iff_not_imp_left.mpr fun hr => no_common_finite h hc hn r (not_not.mp hr)

theorem arrow_values [CharZero M] (h : DiagramAt x t A)
    (hc : CriticalPairData (chart A) p q) (hn : p-q ≠ 0) (ht : ∀ i, t i-q ≠ 0) :
    FractionValues (arrowFactor A p) (arrowFactor A q) x (criticalImage p q t) := by
  have he (i) := arrow_identity h hc (x i) (t i)
  simp only [h.pairs,mul_zero,sub_eq_zero] at he
  constructor
  · intro i hi
    have hh := he i
    rw [hi,zero_mul,eq_comm] at hh
    exact no_common_finite h hc hn _ ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ (ht i))) hi
  · intro i
    rw [criticalImage,moving,div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ (ht i))]
    exact he i

end Septic.Diagram
