import Septic.NinetyArithmetic
import Septic.NinetyColors

/-! Записка 52. Запрет значений 2, кратного λ, кратного λ на трёх точках для квадратичного коварианта. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {l t x y s : F}

theorem evaluated (P : F[X]) (hd : P.natDegree ≤ 2) (t : F) :
    P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t^2 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < 3 by omega)]
  simp [sum_range_succ]

theorem valued {k M : Type} [Field k] [Field M] [Algebra k M] {w : Pic.Place k M}
    {x : M} {t : k} (h : Pic.Value w x t) (P : k[X]) (hd : P.natDegree ≤ 2) :
    Pic.Value w (aeval x P) (P.eval t) := by
  rw [evaluated P hd,aeval_def,eval₂_eq_sum_range' _ (show P.natDegree < 3 by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
  exact vadd (vadd (Pic.value_const _ _) (vmul (Pic.value_const _ _) h))
    (vmul (Pic.value_const _ _) (vpow h 2))

theorem forbidden [CharZero F] (h : Parameter l) {P : F[X]} (hd : P.natDegree ≤ 2)
    (hi : IsIntegral ℤ (P.coeff 2)) (hv : P.eval l = 2)
    (h₀ : IsIntegral ℤ (P.eval 0 / l)) (h₁ : IsIntegral ℤ (P.eval 1 / l)) : False := by
  have hn := h.ne_zero
  have he : 18/l = P.coeff 2 * (9*l-9) +
      (P.eval 1/l - P.eval 0/l)*(9*l) + P.eval 0/l*9 := by
    rw [evaluated P hd] at hv
    rw [evaluated P hd,evaluated P hd]
    field_simp
    linear_combination -9*hv
  apply h.inverse
  rw [he]
  have h9 : IsIntegral ℤ (9:F) := integer_cast 9
  exact ((hi.mul (h.nine.sub h9)).add ((h₁.sub h₀).mul h.nine)).add (h₀.mul h9)

end Septic.Ninety
