import Septic.CostMoments

/-! Записка 58. §9. Конечность проективного нуль-множества первых шести степенных сумм. -/
namespace Septic.Price
open Finset Polynomial
variable {k D : Type} [Field k] [Field D] [Algebra k D] {x : Fin 7 → D}

theorem power_seven [CharZero D] (hx : Cost.Moments 6 x) (i j : Fin 7) :
    x i ^ 7 = x j ^ 7 := by
  let P := pointsPolynomial univ x
  have hd : P.natDegree = 7 := by simp [P,pointsPolynomial]
  have hm : P.Monic := monic_prod_X_sub_C x univ
  have he : P = X^7 + C (P.coeff 0) := by
    ext d
    rw [coeff_add,coeff_X_pow,coeff_C]
    by_cases h : d = 0
    · simp [h]
    by_cases ht : d = 7
    · rw [ht,← hd,hm.coeff_natDegree,hd]
      simp
    rw [if_neg (by omega),if_neg (by omega),add_zero]
    rcases lt_or_gt_of_ne ht with hl|hu
    · have hh := hx.coeff (j:=7-d) (by omega) (by omega) (by omega)
      rw [Nat.sub_sub_self hl.le] at hh
      exact hh
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)
  have hz (s : Fin 7) : x s ^ 7 + P.coeff 0 = 0 := by
    have hh : P.eval (x s) = 0 := by
      rw [show P = pointsPolynomial univ x from rfl,pointsPolynomial,eval_prod]
      exact prod_eq_zero (mem_univ s) (by simp)
    rw [he,eval_add,eval_pow,eval_X,eval_C] at hh
    exact hh
  exact add_right_cancel ((hz i).trans (hz j).symm)

theorem power_constant [CharZero D] (hx : Cost.Moments 6 x) (i j : Fin 7) (hj : x j ≠ 0) :
    IsAlgebraic k (x i / x j) := by
  apply IsAlgebraic.of_pow (n:=7) (by decide)
  rw [div_pow,power_seven hx i j,div_self (pow_ne_zero _ hj)]
  exact isAlgebraic_one

end Septic.Price
