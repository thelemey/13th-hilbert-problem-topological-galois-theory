import Septic.QuadraticVelocity

/-! Записка 43, §3. Учитываем движение числителя и знаменателя
дробно-линейного преобразования при дифференцировании. -/
namespace Septic

variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q t : M}

def moving (p q t : M) := (t-p)/(t-q)

theorem moving_derivative (d : Derivation k M M) :
    d (moving p q t) =
      ((p-q)*d t - (t-q)*d p + (t-p)*d q) / (t-q)^2 := by
  rw [moving,d.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_sub,map_sub,
    div_eq_mul_inv,inv_pow]
  ring

theorem moving_equation (d : Derivation k M M) (hp : t-p ≠ 0) (hq : t-q ≠ 0)
    {A B C : M} (h : d (moving p q t ^ 2) =
      A + B * moving p q t ^ 2 + C * (moving p q t ^ 2)^2) :
    2*(p-q)*d t = 2*(t-q)*d p - 2*(t-p)*d q +
      A*((t-q)^3/(t-p)) + B*(t-p)*(t-q) + C*((t-p)^3/(t-q)) := by
  rw [pow_two,Derivation.leibniz,smul_eq_mul,moving_derivative] at h
  unfold moving at h
  field_simp [hp,hq] at h ⊢
  linear_combination h

theorem pole_part (hp : t-p ≠ 0) :
    (t-q)^3/(t-p) = t^2 + (p-3*q)*t + (p^2-3*p*q+3*q^2) + (p-q)^3*(t-p)⁻¹ := by
  field_simp
  ring

theorem expanded_equation (d : Derivation k M M) (hp : t-p ≠ 0) (hq : t-q ≠ 0)
    {A B C : M} (h : d (moving p q t ^ 2) =
      A + B * moving p q t ^ 2 + C * (moving p q t ^ 2)^2) :
    2*(p-q)*d t = (-2*q*d p + 2*p*d q + A*(p^2-3*p*q+3*q^2) + B*p*q +
      C*(q^2-3*q*p+3*p^2)) + (2*d p-2*d q+A*(p-3*q)-B*(p+q)+C*(q-3*p))*t +
      (A+B+C)*t^2 + A*(p-q)^3*(t-p)⁻¹ + C*(q-p)^3*(t-q)⁻¹ := by
  rw [moving_equation d hp hq h,pole_part hp,pole_part hq]
  ring

end Septic
