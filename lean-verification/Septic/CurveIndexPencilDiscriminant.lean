import Septic.CurveIndexPencilCritical
import Septic.CurveIndexPencilPoleCount
import Septic.SevenDiscriminant

/-! Записка 04. §§4, 7. Дискриминант нормированного пучка. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

def discFactor (j : ℕ) (M : Type) [Field M] :=
  (7-(j:M))^7 * (criticalMark j M + 1)^j

theorem pencil_at_value (hz : sevenPolynomial z = pencil j s) (x : M) :
    ∏ i, (z i - x) = -(pencil j s).eval x := by
  have he (i) : z i - x = -(x - z i) := (neg_sub _ _).symm
  rw [← hz,prod_congr rfl (fun i _ => he i),prod_neg]
  norm_num [sevenPolynomial,pointsPolynomial,eval_prod,Label]

theorem pencil_shifted_product (hj : j = 1 ∨ j = 2)
    (hz : sevenPolynomial z = pencil j s) : ∏ i, (z i + 1) = 1 := by
  have he := pencil_at_value hz (-1)
  norm_num [pencil_eval,zero_pow (show j ≠ 0 by omega)] at he
  exact he

variable [CharZero M]

theorem discFactor_ne (hj : j = 1 ∨ j = 2) (M : Type) [Field M] [CharZero M] :
    discFactor j M ≠ 0 := by
  rcases hj with rfl|rfl <;> norm_num [discFactor,criticalMark]

theorem pencil_critical_product (hj : j = 1 ∨ j = 2)
    (hz : sevenPolynomial z = pencil j s) :
    ∏ i, ((7-(j:M))*z i+7) = -(discFactor j M * (criticalParameter j M - s)) := by
  let c := criticalMark j M
  have hl (i) : (7-(j:M))*z i+7 = (7-(j:M))*(z i-c) := by
    rcases hj with rfl|rfl <;> norm_num [c,criticalMark] <;> ring
  have he : c^7 = criticalParameter j M*(c+1)^j := (critical_data hj M).2.1
  rw [prod_congr rfl (fun i _ => hl i),prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,pencil_at_value hz,pencil_eval,he]
  unfold discFactor c
  ring

theorem pencil_discriminant (hj : j = 1 ∨ j = 2)
    (hz : sevenPolynomial z = pencil j s) :
    delta z ^ 2 = s^6 * (discFactor j M * (criticalParameter j M - s)) := by
  have he := prod_congr (s₁:=univ) rfl fun i _ => (pencil_at hz i).derivative hj
  rw [prod_mul_distrib,pencil_shifted_product hj hz,one_mul,prod_mul_distrib,prod_pow,
    pencil_product hz,pencil_critical_product hj hz,← hz,derivative_product,mul_neg] at he
  exact neg_injective he

end Septic.CurveIndex
