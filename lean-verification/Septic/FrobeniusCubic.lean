import Septic.FrobeniusPencil

/-! Записка 54. §4. Кубика Вейерштрасса для кривой двух корней и обратные рациональные функции. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
variable (he : sextic u v = 0) (h₀ : u ≠ 0) (h₁ : u ≠ 1) (h₃ : u ≠ 3)
include he h₀ h₁ h₃

theorem determinant_ne : 7*u-6-coord u v*(6*u-2) ≠ 0 := by
  intro hn
  have ha := bottom_ne he h₀ h₁ h₃
  apply determinants h₀ h₁ h₃ v
  rw [sub_eq_zero.mp hn,mul_right_comm,coord,div_mul_cancel₀ _ ha,mul_comm,sub_self]

theorem prod_coord : v * denom (coord u v)^2 = prodNumer (coord u v) := by
  let t := coord u v
  have ht : t * bottomCubic u v = topCubic u v := div_mul_cancel₀ _ (bottom_ne he h₀ h₁ h₃)
  have hs : u * denom t = sumNumer t := sum_coord he h₀ h₁ h₃
  have hd : (7*u-6-t*(6*u-2))*denom t ≠ 0 :=
    mul_ne_zero (determinant_ne he h₀ h₁ h₃) (denom_ne he h₀ h₁ h₃)
  have hp := prod_eq t
  rw [← hs] at hp
  apply mul_left_cancel₀ hd
  change _ * (v * denom t ^ 2) = _ * prodNumer t
  unfold bottomCubic topCubic at ht
  linear_combination -hp - denom t ^ 3 * ht

omit he h₀ h₁ h₃ in
theorem cubic_pair (hn : y ≠ z) (hf : Ninety.f 14 y = Ninety.f 14 z)
    (h₀ : y+z ≠ 0) (h₁ : y+z ≠ 1) (h₃ : y+z ≠ 3) :
    let t := coord (y+z) (y*z)
    let w := ordinate y z
    t ≠ 0 ∧ denom t ≠ 0 ∧ w ≠ 0 ∧ w^2 = cubic t ∧
      y = (sumNumer t+t*w)/(2*denom t) ∧ z = (sumNumer t-t*w)/(2*denom t) := by
  intro t w
  have he := on_sextic hn hf
  have ht : t ≠ 0 := coord_ne he h₀ h₁ h₃
  have hd : denom t ≠ 0 := denom_ne he h₀ h₁ h₃
  have hs : (y+z) * denom t = sumNumer t := sum_coord he h₀ h₁ h₃
  have hp : (y*z) * denom t ^ 2 = prodNumer t := prod_coord he h₀ h₁ h₃
  have hw : w ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn) hd) ht
  have hh : t*w = (y-z)*denom t := mul_div_cancel₀ _ ht
  refine ⟨ht,hd,hw,?_,?_,?_⟩
  · have hc := cubic_eq t
    rw [← hs,← hp] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    rw [← mul_pow,hh,← hc]
    ring
  · rw [← hs,hh,eq_div_iff (mul_ne_zero (two_ne R) hd)]
    ring
  · rw [← hs,hh,eq_div_iff (mul_ne_zero (two_ne R) hd)]
    ring

omit he h₀ h₁ h₃ [CharP R 17] in
theorem antisymmetric (y z : R) : ordinate z y = -ordinate y z := by
  unfold ordinate
  rw [add_comm z y,mul_comm z y,← neg_sub y z,neg_mul,neg_div]

end Septic.Frobenius
