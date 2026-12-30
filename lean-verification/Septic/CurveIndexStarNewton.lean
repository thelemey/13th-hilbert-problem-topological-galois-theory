import Septic.CurveIndexStarPoint
import Septic.CostMoments

/-! Записка 04. §§4, 7. Шестая и седьмая суммы через два оставшихся коэффициента. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}
open Cost Polynomial
variable [CharZero k]

theorem Star.leading (h : Star x) {j : ℕ} (hj : 0 < j) (hl : j ≤ 5) :
    (rev x).coeff j = 0 := by
  rw [rev_coeff x (by omega)]
  exact Moments.coeff (m:=5) h.moments hj hl (by omega)

theorem Star.sixth_sum (h : Star x) :
    ∑ i, x i ^ 6 = -((pointsPolynomial univ x).coeff 1 * 6) := by
  have he := newton x 5
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by decide : 0 < 5+1)),rev_zero,one_mul] at he
  · have hh : (rev x).coeff 6 = (pointsPolynomial univ x).coeff 1 :=
      rev_coeff x (j:=6) (by decide)
    norm_num [hh] at he
    rw [he,neg_neg]
  intro j hj hn
  have hu := mem_range.mp hj
  rw [h.leading (by omega) (by omega),zero_mul]

theorem Star.seventh_sum (h : Star x) :
    ∑ i, x i ^ 7 = -((pointsPolynomial univ x).coeff 0 * 7) := by
  have he := newton x 6
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by decide : 0 < 6+1)),rev_zero,one_mul] at he
  · have hh : (rev x).coeff 7 = (pointsPolynomial univ x).coeff 0 :=
      rev_coeff x (j:=7) (by decide)
    norm_num [hh] at he
    rw [he,neg_neg]
  intro j hj hn
  have hu := mem_range.mp hj
  by_cases hj' : j ≤ 5
  · rw [h.leading (by omega) hj',zero_mul]
  have hs : ∑ i, x i ^ (6-j+1) = 0 := h.moments ⟨6-j,by omega⟩
  rw [hs,mul_zero]

theorem Star.seventh_zero (h : Star x) : (∑ i, x i ^ 7 = 0) ↔ ∃ i, x i = 0 := by
  rw [h.seventh_sum,coeff_zero_eq_eval_zero,pointsPolynomial,eval_prod]
  simp [prod_eq_zero_iff]

end Septic.CurveIndex
