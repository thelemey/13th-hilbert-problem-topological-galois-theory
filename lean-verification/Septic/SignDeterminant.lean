import Septic.FiberRatio
import Mathlib.Tactic.Ring

/-! Записка 45, §§3–4. Точное тождество для четырёх вариантов
знаков определителя, с точностью до общей смены знака. -/
namespace Septic
variable {M : Type} [Field M]

def signDet (a b c x y z : M) := (b-c)*x + (c-a)*y + (a-b)*z

private theorem four_linear_factors (x y z : M) :
    (x+y+z)*(-x+y+z)*(x+ -y+z)*(-x+ -y+z) =
      (x^2+y^2-z^2)^2-4*x^2*y^2 := by ring

private theorem four_quadratic_values (a b c p q : M) :
    ((b-c)^2*((a-p)*(a-q)) + (c-a)^2*((b-p)*(b-q)) -
      (a-b)^2*((c-p)*(c-q)))^2 -
      4*((b-c)^2*((a-p)*(a-q)))*((c-a)^2*((b-p)*(b-q))) =
      (a-b)^2*(a-c)^2*(b-c)^2*(p-q)^2 := by ring

theorem sign_product {a b c x y z p q s : M}
    (hx : x^2 = s*((a-p)*(a-q))) (hy : y^2 = s*((b-p)*(b-q)))
    (hz : z^2 = s*((c-p)*(c-q))) :
    signDet a b c x y z * signDet a b c (-x) y z *
      signDet a b c x (-y) z * signDet a b c (-x) (-y) z =
      s^2*((a-b)^2*(a-c)^2*(b-c)^2*(p-q)^2) := by
  simp only [signDet,mul_neg]
  rw [four_linear_factors,mul_pow,mul_pow,mul_pow,hx,hy,hz,
    ← four_quadratic_values]
  generalize (a-p)*(a-q) = A
  generalize (b-p)*(b-q) = B
  generalize (c-p)*(c-q) = C
  ring

theorem signDet_ne {a b c x y z p q s : M}
    (hx : x^2 = s*((a-p)*(a-q))) (hy : y^2 = s*((b-p)*(b-q)))
    (hz : z^2 = s*((c-p)*(c-q))) (hs : s ≠ 0) (hp : p ≠ q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : signDet a b c x y z ≠ 0 := by
  have hn := mul_ne_zero (pow_ne_zero 2 hs)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hab))
      (pow_ne_zero 2 (sub_ne_zero.mpr hac))) (pow_ne_zero 2 (sub_ne_zero.mpr hbc)))
      (pow_ne_zero 2 (sub_ne_zero.mpr hp)))
  rw [← sign_product hx hy hz] at hn
  exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))

end Septic
