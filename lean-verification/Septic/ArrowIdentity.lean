import Septic.IndependentCritical
import Septic.CriticalFraction

/-! Записка 47. Из матрицы диаграммы получаем две явные дроби.
Тождество после перемножения крест-накрест справедливо на всей
аффинной плоскости. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M}
    {x t : Label → M} {D : IntermediateField k M} {A U W : Form M} {z : Row M}
open Polynomial

noncomputable def columnPolynomial (A : Form M) (l : Fin 3) : M[X] :=
  C (A 0 l) + C (A 1 l) * X + C (A 2 l) * X^2

noncomputable def arrowFactor (A : Form M) (p : M) : M[X] :=
  C (2*p)*columnPolynomial A 0 + C (p^2)*columnPolynomial A 1

theorem arrow_eval (A : Form M) (p r : M) :
    aeval r (arrowFactor A p) = 2*p*specialize A r 0 + p^2*specialize A r 1 := by
  simp [arrowFactor,columnPolynomial,specialize,quad,transpose]

theorem arrow_degree (A : Form M) (p : M) : (arrowFactor A p).natDegree ≤ 2 := by
  unfold arrowFactor columnPolynomial
  compute_degree!

theorem no_common_finite [CharZero M] (h : DiagramAt x t A)
    (hc : CriticalPairData (chart A) p q) (hn : p-q ≠ 0) (r : M)
    (hp : aeval r (arrowFactor A p) = 0) (hq : aeval r (arrowFactor A q) = 0) : False := by
  rw [arrow_eval] at hp hq
  have he : p*q*(p-q)*specialize A r 1 = 0 := by linear_combination q*hp - p*hq
  have hv := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero hc.left hc.right) hn)
  rw [hv,mul_zero,add_zero] at hp
  exact (h.nontrivial r).elim (fun hu => mul_ne_zero (mul_ne_zero two_ne_zero hc.left) hu hp)
    (fun hu => hu hv)

theorem arrow_identity [CharZero M] (h : DiagramAt x t A)
    (hc : CriticalPairData (chart A) p q) (r s : M) :
    aeval r (arrowFactor A q) * (s-p)^2 - aeval r (arrowFactor A p) * (s-q)^2 =
      2*p*q*(p-q)*atPair A r s := by
  rw [arrow_eval,arrow_eval,atPair,quad,h.specialized,hc.sum,hc.product]
  have hp := hc.left
  have hq := hc.right
  field_simp
  ring

end Septic.Diagram
