import Septic.HamiltonTangent
import Septic.HamiltonFour

/-! Записка 51. Логарифмические скорости с нулевыми моментами до третьего порядка. -/
namespace Septic.Parameters
open Finset
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {X : Label → M} {i j : Label} (d : Derivation F M M)

theorem differentiate_prod (hn : ∀ i, X i ≠ 0) (s : Finset Label) :
    d (∏ i ∈ s, X i) = (∏ i ∈ s, X i) * ∑ i ∈ s, d (X i) / X i := by
  induction s using Finset.induction_on with
  | empty => simp [d.map_one_eq_zero]
  | @insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,d.leibniz,ih,smul_eq_mul,smul_eq_mul]
    have he := hn j
    field_simp
    ring

variable [CharZero M]

theorem speeds_sum (h : Hamilton X) (hp : ∏ i, X i = -1) (a b c : M) :
    ∑ i, (X i-a)*(X i-b)*(X i-c)*(d (X i) / X i) = 0 := by
  have hn : ∀ i, X i ≠ 0 := fun i =>
    prod_ne_zero_iff.mp (hp ▸ (show (-1:M) ≠ 0 from neg_ne_zero.mpr one_ne_zero) :
      ∏ j, X j ≠ 0) i (mem_univ i)
  have h₀ := differentiate_prod d hn univ
  simp only [hp,map_neg,d.map_one_eq_zero,neg_zero,neg_one_mul,zero_eq_neg] at h₀
  have h₁ := congrArg d h.1
  rw [map_sum,map_zero] at h₁
  have h₃ : ∑ i, X i^2*d (X i) = 0 := by
    have hu := congrArg d h.2.2
    norm_num [map_sum,d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,← mul_sum] at hu
    exact hu
  have he (i) : (X i-a)*(X i-b)*(X i-c)*(d (X i) / X i) =
      X i^2*d (X i) - (a+b+c)*(X i*d (X i)) + (a*b+a*c+b*c)*d (X i)
       - (a*b*c)*(d (X i)/X i) := by
    have hh := hn i
    field_simp
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,h₁,h.sum_velocity d,h₃,
    mul_zero,sub_zero,add_zero]
  rw [h₀,mul_zero,sub_zero]

end Septic.Parameters
