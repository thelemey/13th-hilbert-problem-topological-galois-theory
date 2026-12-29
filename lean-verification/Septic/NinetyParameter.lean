import Septic.HamiltonPoints

/-! Записка 52. Параметр λ, многочлен степени семь и его две дополнительные критические точки. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {l t x y s : F}

def Parameter (l : F) : Prop := 27*l^2-18*l-25 = 0

def f (l t : F) := t^4*(t-1)^2*(t-l)

def q (l t : F) := 7*t^2-(6*l+5)*t+4*l

def velocity (l t : F) := t^3*(t-1)*q l t

def branch (l : F) := (25600-39168*l)/1750329

def residual (l t : F) := 1323*t^3+(945*l-756)*t^2+168*t+144*l-160

theorem choose_parameter (hr : x^2 = 21) : Parameter ((3+2*x)/9) := by
  unfold Parameter
  linear_combination (4/3)*hr

theorem Parameter.ne_zero (h : Parameter l) : l ≠ 0 := by
  rintro rfl
  norm_num [Parameter] at h

theorem Parameter.ne_one (h : Parameter l) : l ≠ 1 := by
  rintro rfl
  norm_num [Parameter] at h

theorem Parameter.branch_ne (h : Parameter l) : branch l ≠ 0 := by
  apply div_ne_zero _ (by norm_num)
  intro he
  unfold Parameter at h
  have hh : (5600000:F) = 0 := by
    linear_combination (2-153*l)*he - 221952*h
  norm_num at hh

theorem Parameter.disc_ne (h : Parameter l) : (6*l+5)^2-112*l ≠ 0 := by
  intro he
  unfold Parameter at h
  have hh : (6125:F) = 0 := by
    linear_combination (108*l+153)*he - (144*l+92)*h
  norm_num at hh

set_option maxHeartbeats 600000 in
theorem Parameter.factorization (h : Parameter l) (t : F) :
    1750329*(f l t-branch l) = 27*q l t^2*residual l t := by
  unfold Parameter at h
  unfold f branch q residual
  linear_combination (-34020*l*t^4 + 45360*l*t^3 - 20304*l*t^2 + 6912*l*t - 2304*l +
    31752*t^5 - 41580*t^4 + 16632*t^3 - 4320*t^2 + 1024)*h

theorem Parameter.common (h : Parameter l) (ht : q l t = 0) : f l t = branch l := by
  have he := h.factorization t
  rw [ht,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))

theorem Parameter.critical (h : Parameter l) (ht : velocity l t = 0) :
    f l t = 0 ∨ f l t = branch l := by
  rcases mul_eq_zero.mp ht with he|he
  · rcases mul_eq_zero.mp he with hz|ho
    · simp [f,pow_eq_zero hz]
    simp [f,sub_eq_zero.mp ho]
  exact .inr (h.common he)

end Septic.Ninety
