import Septic.HasseCechLaurent

/-! Записка 55. §§4–5. Коэффициенты сдвинутого многочлена Лорана и подстановка в поле кривой. -/
namespace Septic.HasseWitt
open Finset Polynomial Pic Ninety IntermediateField
open scoped Classical WithZero IntermediateField LaurentPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {d : ℕ} (ht : Transcendental k t)

namespace Cech

open LaurentPolynomial

theorem single_coeff (a : k) (m n : ℤ) :
    (LaurentPolynomial.C a * T m : k[T;T⁻¹]) n = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T,Finsupp.single_apply]

theorem shift_coeff (p : k[T;T⁻¹]) (m n : ℤ) : (p * T m : k[T;T⁻¹]) n = p (n-m) := by
  change (p * AddMonoidAlgebra.single m (1:k)) n = _
  rw [AddMonoidAlgebra.mul_single_apply,mul_one,sub_eq_add_neg]

theorem polynomial_coeff (P : k[X]) (n : ℤ) :
    toLaurent P n = if 0 ≤ n then P.coeff n.toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,coeff_add]
    change toLaurent p n + toLaurent q n = _
    rw [hp,hq]
    split <;> simp
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,toLaurent_C,toLaurent_X_pow,single_coeff,coeff_C_mul,
      coeff_X_pow]
    by_cases hn : 0 ≤ n
    · rw [if_pos hn]
      have he : (m:ℤ) = n ↔ m = n.toNat := by omega
      simp only [he,eq_comm (a:=n.toNat)]
      split <;> simp
    rw [if_neg hn,if_neg (by omega)]

theorem shifted_coeff (P : k[X]) (n l : ℕ) :
    (toLaurent P * T (-(n:ℤ)) : k[T;T⁻¹]) (-(l:ℤ)) =
      if l ≤ n then P.coeff (n-l) else 0 := by
  rw [shift_coeff,polynomial_coeff]
  split <;> split <;> first | rfl | (congr 1;omega)

theorem realize_inverse (P : k[X]) :
    realize ht (invert (toLaurent P)) = aeval t⁻¹ P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,toLaurent_C,toLaurent_X_pow,
      map_mul,invert_C,invert_T,map_mul,realize_C,realize_T,zpow_neg,zpow_natCast,
      map_mul,aeval_C,map_pow,aeval_X,inv_pow]

theorem realize_sum (p : k[T;T⁻¹]) :
    realize ht p = ∑ n ∈ p.support, algebraMap k M (p n) * t^n := by
  have he : (∑ n ∈ p.support, Finsupp.single n (p n) : k[T;T⁻¹]) = p :=
    Finsupp.sum_single p
  conv_lhs => rw [← he,map_sum]
  exact sum_congr rfl fun n _ => realize_single ht n (p n)


end Cech

end Septic.HasseWitt
