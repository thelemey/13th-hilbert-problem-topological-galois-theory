import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Записка 39, §4. Якобиан трёх различных простых корней.
D₁, D₂, D₃ заданы на общем поле корней и нормированы на a, b, c. -/

namespace Septic
variable {k M : Type} [Field k] [Field M] [Algebra k M]

def f (a b c x : M) := x^7 + a*x^3 + b*x^2 + c*x + 1
def fx (a b c x : M) := 7*x^6 + 3*a*x^2 + 2*b*x + c

theorem root_ne_zero {a b c x : M} (h : f a b c x = 0) : x ≠ 0 := by
  rintro rfl
  simp [f] at h

theorem implicit_derivative (D : Derivation k M M) {a b c x : M}
    (h : f a b c x = 0) (hs : fx a b c x ≠ 0) :
    D x = -(x^3 * D a + x^2 * D b + x * D c) / fx a b c x := by
  apply (eq_div_iff hs).mpr
  have e := congrArg D h
  simp only [f, map_add, D.leibniz, D.leibniz_pow, D.map_one_eq_zero, map_zero,
    smul_eq_mul, nsmul_eq_mul] at e
  unfold fx
  linear_combination e

/-- This includes the sign from the three implicit derivatives. -/
theorem jacobian
    (p q r : Derivation k M M) {a b c x y z : M}
    (hp : p a = 1 ∧ p b = 0 ∧ p c = 0)
    (hq : q a = 0 ∧ q b = 1 ∧ q c = 0)
    (hr : r a = 0 ∧ r b = 0 ∧ r c = 1)
    (hx : f a b c x = 0) (hy : f a b c y = 0) (hz : f a b c z = 0)
    (sx : fx a b c x ≠ 0) (sy : fx a b c y ≠ 0) (sz : fx a b c z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let J := Matrix.det !![p x, q x, r x; p y, q y, r y; p z, q z, r z]
    J = x*y*z*(y-x)*(z-x)*(z-y) / (fx a b c x * fx a b c y * fx a b c z) ∧
      J ≠ 0 := by
  intro J
  have formula : J = x*y*z*(y-x)*(z-x)*(z-y) /
      (fx a b c x * fx a b c y * fx a b c z) := by
    unfold J
    rw [Matrix.det_fin_three]
    simp [implicit_derivative _ hx sx, implicit_derivative _ hy sy,
      implicit_derivative _ hz sz, hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2,
      hr.1, hr.2.1, hr.2.2]
    field_simp
    ring
  refine ⟨formula, ?_⟩
  rw [formula]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (root_ne_zero hx) (root_ne_zero hy)) (root_ne_zero hz))
    (sub_ne_zero.mpr hxy.symm)) (sub_ne_zero.mpr hxz.symm)) (sub_ne_zero.mpr hyz.symm))
    (mul_ne_zero (mul_ne_zero sx sy) sz)

end Septic
