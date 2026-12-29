import Septic.FrobeniusAdjoints

/-! Записка 54. §4. Разрешение симметричного уравнения относительно суммы и произведения корней. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}

def homogeneous (a b : R) := 3*a^3-6*b*a^2+2*b^2*a-7*b^3

set_option maxHeartbeats 3200000 in
theorem identity (u v : R) :
    let a := bottomCubic u v
    let b := topCubic u v
    u*homogeneous a b - b*(7*a-8*b)*a = (8*u^4-6*u^3+5*u^2-7*u)*sextic u v := by
  dsimp only [homogeneous,topCubic,bottomCubic,sextic]
  linear_combination (-2*u^10 + 4*u^9 - 7*u^8*v + 19*u^7*v - 5*u^7 + 75*u^6*v^2 - 8*u^6*v + 5*u^6 - 201*u^5*v^2 + 9*u^5*v - 3*u^5 - 157*u^4*v^3 + 206*u^4*v^2 - 18*u^4*v + u^4 + 424*u^3*v^3 - 111*u^3*v^2 + 5*u^3*v - 439*u^2*v^3 + 26*u^2*v^2 + 197*u*v^3 + 5*u*v^2 - 24*v^3) * seventeen_eq_zero R

omit [CharP R 17] in
theorem homogeneous_eq (a b : R) (ha : a ≠ 0) : homogeneous a b = denom (b/a)*a^3 := by
  unfold homogeneous denom
  field_simp

theorem determinants (h₀ : u ≠ 0) (h₁ : u ≠ 1) (h₃ : u ≠ 3) (v : R) :
    (7*u-6)*bottomCubic u v - (6*u-2)*topCubic u v ≠ 0 := by
  rw [resultant]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne R) h₀)
    (pow_ne_zero _ (sub_ne_zero.mpr h₁))) (sub_ne_zero.mpr h₃)

variable (he : sextic u v = 0) (h₀ : u ≠ 0) (h₁ : u ≠ 1) (h₃ : u ≠ 3)
include he h₀ h₁ h₃

theorem bottom_ne : bottomCubic u v ≠ 0 := by
  intro ha
  have hc := determinants h₀ h₁ h₃ v
  have hb : topCubic u v ≠ 0 := by
    intro hb
    exact hc (by rw [ha,hb];ring)
  have hh := identity u v
  norm_num [ha,he,homogeneous] at hh
  exact hb ((hh.resolve_left h₀).resolve_left (seven_ne R))

theorem sum_coord : u * denom (coord u v) = sumNumer (coord u v) := by
  have ha := bottom_ne he h₀ h₁ h₃
  have hh := identity u v
  dsimp only at hh
  rw [he,mul_zero,sub_eq_zero,homogeneous_eq _ _ ha] at hh
  apply mul_right_cancel₀ (pow_ne_zero 3 ha)
  rw [mul_assoc,coord,hh]
  unfold sumNumer
  field_simp

theorem denom_ne : denom (coord u v) ≠ 0 := by
  intro hd
  have hu := sum_coord he h₀ h₁ h₃
  have hh := coprime (coord u v)
  rw [← hu,hd] at hh
  simp at hh

theorem coord_ne : coord u v ≠ 0 := by
  intro ht
  have hh := mul_ne_zero h₀ (denom_ne he h₀ h₁ h₃)
  rw [sum_coord he h₀ h₁ h₃,ht,sumNumer,zero_mul] at hh
  exact hh rfl

end Septic.Frobenius
