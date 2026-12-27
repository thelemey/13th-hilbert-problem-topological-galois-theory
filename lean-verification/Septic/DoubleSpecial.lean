import Septic.HamiltonPole

/-! Записка 46. Для семёрки с нулём и пятью корнями единицы,
где единица удвоена, вычисляем гессиан. Явное тождество Безу
исключает кратные корни вне удвоенной метки. -/
namespace Septic
open Polynomial
variable {M : Type} [Field M]

noncomputable def exceptionalSeven (M : Type) [Field M] : M[X] :=
  X*(X^5-1)*(X-1)

theorem exceptional_hessian :
    hessian7 (exceptionalSeven M) = -6*X^10-140*X^7+290*X^6-138*X^5-10*X^2+10*X-6 := by
  simp only [exceptionalSeven,hessian7,derivative_mul,map_add,map_sub,derivative_one,
    derivative_X,derivative_X_pow]
  norm_num [map_ofNat]
  ring

theorem exceptional_bezout [CharZero M] (z : M)
    (h : eval z (hessian7 (exceptionalSeven M)) = 0)
    (hd : eval z (derivative (hessian7 (exceptionalSeven M))) = 0) : z = 1 := by
  rw [exceptional_hessian] at h hd
  simp only [map_add,map_sub,map_neg,derivative_mul,derivative_X_pow,derivative_X,derivative_ofNat,
    eval_add,eval_sub,eval_neg,eval_mul,eval_pow,eval_X,eval_C,eval_zero,eval_one,eval_ofNat] at h hd
  norm_num at h hd
  apply mul_left_cancel₀ (by norm_num : (3720299187500:M) ≠ 0)
  linear_combination
    (-22256737170*z^7 - 76200472740*z^6 - 136037404710*z^5 - 529718315690*z^4 -
      751988710840*z^3 - 413636486445*z^2 + 213128580850*z + 620901554045)*h +
    (2225673717*z^8 + 7620047274*z^7 + 13603740471*z^6 + 68551547588*z^5 +
      85509510140*z^4 + 14864165723*z^3 - 80353837534*z^2 - 119972459431*z + 511013677)*hd

theorem exceptional_not_hamiltonian [CharZero M] {t : Label → M}
    (ht : sevenPolynomial t = exceptionalSeven M) : ¬ Hamiltonian t := by
  rintro ⟨z,hz⟩
  have hh := hamilton_pole_double hz
  rw [ht] at hh
  cases z with
  | none =>
    have hd : (hessian7 (exceptionalSeven M)).natDegree = 10 := by
      rw [exceptional_hessian]
      compute_degree!
    exact (by omega : ¬ (hessian7 (exceptionalSeven M)).natDegree ≤ 8) hh
  | some z =>
    obtain ⟨hn,h₁,h₂⟩ := hh
    rw [exceptional_bezout z h₁ h₂] at hn
    simp [exceptionalSeven] at hn

end Septic
