import Septic.RootLabels
import Mathlib.Algebra.Polynomial.Reverse

/-! Записка 44, §1. Первые три тождества Ньютона для произвольной
конечной семьи с повторениями. Коэффициенты считаются от старшего. -/
namespace Septic
open Polynomial Finset

variable {ι M : Type} [Field M]

noncomputable def pointsPolynomial (s : Finset ι) (x : ι → M) :=
  ∏ i ∈ s, (X - C (x i))

theorem reverse_factor (x : M) :
    (X-C x).reverse = 1-C x*X := by
  rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]

theorem newton_three (s : Finset ι) (x : ι → M) :
    let P := (pointsPolynomial s x).reverse
    P.coeff 0 = 1 ∧ P.coeff 1 = -(∑ i ∈ s, x i) ∧
    2*P.coeff 2 = (∑ i ∈ s, x i)^2 - ∑ i ∈ s, x i^2 ∧
    6*P.coeff 3 = -(∑ i ∈ s, x i)^3 +
      3*(∑ i ∈ s, x i)*(∑ i ∈ s, x i^2) - 2*∑ i ∈ s, x i^3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pointsPolynomial,Polynomial.reverse,reflect_one,coeff_one]
  | @insert i s hi ih =>
    let P := (pointsPolynomial s x).reverse
    have hh : (pointsPolynomial (insert i s) x).reverse = P-C (x i)*X*P := by
      unfold pointsPolynomial
      rw [prod_insert hi,reverse_mul_of_domain,reverse_factor,sub_mul,one_mul]
      rfl
    have hc (n : ℕ) : (P-C (x i)*X*P).coeff (n+1) =
        P.coeff (n+1) - x i*P.coeff n := by
      rw [coeff_sub,mul_assoc,coeff_C_mul,coeff_X_mul]
    obtain ⟨h₀,h₁,h₂,h₃⟩ := ih
    change P.coeff 0 = _ at h₀
    change P.coeff 1 = _ at h₁
    change 2*P.coeff 2 = _ at h₂
    change 6*P.coeff 3 = _ at h₃
    dsimp only
    rw [hh,sum_insert hi,sum_insert hi,sum_insert hi]
    refine ⟨?_,?_,?_,?_⟩
    · rw [coeff_sub,mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero,sub_zero,h₀]
    · rw [hc 0,h₀,h₁]; ring
    · rw [hc 1,h₁]; linear_combination h₂
    · rw [hc 2]; linear_combination h₃ - 3*x i*h₂

end Septic
