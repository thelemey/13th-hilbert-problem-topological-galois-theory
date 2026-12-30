import Septic.MotionsCritical

/-! Записка 61. §5. Логарифмические скорости вдоль направления с заданным частным. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {i j : Fin n} {y : Fin n → M}
variable [CharZero M]

namespace Family
variable (h : Family k n m f)
include h

omit [CharZero M] h in
theorem at_critical (he : flow D n f P = f * Q) (hw : (critical n f).IsRoot w) :
    -(w * eval w (diff D f) * eval w (derivative P)) = eval w f * eval w Q := by
  have ht := congrArg (eval w) he
  rwa [flow_apply,eval_sub,eval_mul,show eval w (critical n f) = 0 from hw,zero_mul,
    zero_sub,eval_mul,eval_mul,eval_X,eval_mul] at ht

theorem regular_at_critical (he : flow D n f P = f * Q) (hw : (critical n f).IsRoot w)
    (hq : eval w Q ≠ 0) : eval w (derivative P) ≠ 0 := by
  intro hz
  have ht := at_critical he hw
  rw [hz,mul_zero,neg_zero] at ht
  exact mul_ne_zero (h.critical_not_root hw) hq ht.symm

theorem log_speed (he : flow D n f P = f * Q) (hw : (critical n f).IsRoot w)
    (hp : eval w (derivative P) ≠ 0) :
    D (target n f w) / target n f w = -(eval w Q) / (w * eval w (derivative P)) := by
  have hz := h.critical_ne hw
  have ht := at_critical he hw
  rw [speed D hw hz,target,div_div_div_cancel_right₀ (pow_ne_zero n hz)]
  apply (div_eq_div_iff (h.critical_not_root hw) (mul_ne_zero hz hp)).mpr
  linear_combination -ht

end Family

end Septic.Motions
