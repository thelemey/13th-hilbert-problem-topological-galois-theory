import Septic.CubicVariation

/-! Записка 49, §7. Сравнение четырёх коэффициентов и
исключение рационального решения после сокращения дроби. -/
namespace Septic.Deformation
open Polynomial
variable {F : Type} [Field F] [CharZero F] {u l b : F} {P Q : F[X]}

omit [CharZero F] in
theorem coefficients (a c u l b : F) :
    2*cubic u * derivative (C a * X + C c) -
        derivative (cubic u)*(C a * X + C c) - variation u l b =
      C (-a-2*l) * X^3 + C (-3*c) * X^2 +
      C (3*u*a-6*l*u-3*b) * X + C (4*u*a-3*u*c-4*l*u-2*b) := by
  rw [cubic_derivative,map_add,derivative_C_mul_X,derivative_C,add_zero]
  simp only [cubic,variation,map_sub,map_mul,map_neg,map_ofNat]
  ring

theorem polynomial_obstruction
    (he : 2*cubic u * derivative P - derivative (cubic u)*P = variation u l b) : b = 0 := by
  obtain ⟨a,c,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (small_degree he)
  have hz := (coefficients a c u l b).symm.trans (sub_eq_zero.mpr he)
  have h₀ := congrArg (fun p : F[X] => p.coeff 0) hz
  have h₁ := congrArg (fun p : F[X] => p.coeff 1) hz
  have h₂ := congrArg (fun p : F[X] => p.coeff 2) hz
  have h₃ := congrArg (fun p : F[X] => p.coeff 3) hz
  simp only [coeff_add,coeff_zero,coeff_C_mul,coeff_X,coeff_C] at h₀ h₁ h₂ h₃
  norm_num at h₀ h₁ h₂ h₃
  linear_combination h₀ - h₁ + u*h₃ + 3*u*h₂

theorem rational_obstruction [IsAlgClosed F] (h₀ : u ≠ 0) (h₁ : u+1 ≠ 0)
    (hq : Q ≠ 0) (hc : IsCoprime P Q)
    (he : 2*cubic u*(derivative P*Q-P*derivative Q) -
      derivative (cubic u)*P*Q = variation u l b*Q^2) : b = 0 := by
  have hd := denominator (cubic_ne u) (cubic_simple h₀ h₁) hq hc he
  rw [derivative_of_natDegree_zero hd,mul_zero,sub_zero] at he
  have hn : Q.coeff 0 ≠ 0 := fun h => hq ((eq_C_of_natDegree_eq_zero hd).trans
    (by rw [h,map_zero]))
  have hi : C (Q.coeff 0)⁻¹ * Q = 1 := by
    conv => lhs; rhs; rw [eq_C_of_natDegree_eq_zero hd]
    rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  apply polynomial_obstruction (P := C (Q.coeff 0)⁻¹ * P) (u := u) (l := l)
  rw [derivative_mul,derivative_C,zero_mul,zero_add]
  apply mul_right_cancel₀ (pow_ne_zero 2 hq)
  linear_combination he + Q*(2*cubic u*derivative P-derivative (cubic u)*P)*hi

end Septic.Deformation
