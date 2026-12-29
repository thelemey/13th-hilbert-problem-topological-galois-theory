import Septic.BranchGradient

/-! Записка 49, §7. Из уравнения fR² = B(P,Q) следует
делимость вронскиана на R. Две формулы для произведения
вронскиана на компоненты градиента нужны также на бесконечности. -/
namespace Septic.Deformation
open Polynomial
variable {F : Type} [Field F] [CharZero F] {v : F} {P Q f R : F[X]}

omit [CharZero F] in
theorem wr_gradient (v : F) (P Q : F[X]) :
    wr P Q*gradP v P Q = Q*derivative (binary v P Q) - 4*derivative Q*binary v P Q ∧
    wr P Q*gradQ v P Q = 4*derivative P*binary v P Q - P*derivative (binary v P Q) := by
  rw [chain,wr]
  constructor
  · linear_combination -derivative Q * euler v P Q
  · linear_combination derivative P * euler v P Q

theorem wr_divisible [IsAlgClosed F] (h₀ : v ≠ 0) (h₁ : v+1 ≠ 0) (hc : IsCoprime P Q)
    (he : f*R^2 = binary v P Q) : R ∣ wr P Q := by
  have hd : R ∣ binary v P Q := he ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) f
  have hh : R ∣ derivative (binary v P Q) := by
    rw [← he,sq,derivative_mul,derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
  obtain ⟨hl,hr⟩ := wr_gradient v P Q
  have ha : R ∣ wr P Q*gradP v P Q := by
    rw [hl]
    exact dvd_sub (dvd_mul_of_dvd_right hh _) (dvd_mul_of_dvd_right hd _)
  have hb : R ∣ wr P Q*gradQ v P Q := by
    rw [hr]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hh _)
  obtain ⟨a,b,h⟩ := gradient_coprime h₀ h₁ hc
  have hz : wr P Q = a*(wr P Q*gradP v P Q)+b*(wr P Q*gradQ v P Q) := by
    linear_combination -wr P Q * h
  rw [hz]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

end Septic.Deformation
