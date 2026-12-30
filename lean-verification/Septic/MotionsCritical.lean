import Septic.MotionsDetect
import Septic.MotionsValues

/-! Записка 61. §5. Ненулевые критические значения и их скорости над любой базой, содержащей нужный корень. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}

noncomputable def target (n : ℕ) (f : M[X]) (w : M) := eval w f / w^n

theorem critical_identity (hw : (critical n f).IsRoot w) :
    w * eval w (derivative f) = (n:M) * eval w f := by
  change eval w (critical n f) = 0 at hw
  rwa [critical,eval_sub,eval_mul,eval_X,eval_mul,eval_C,sub_eq_zero] at hw

theorem speed (D : Derivation k M M) (hw : (critical n f).IsRoot w) (hz : w ≠ 0) :
    D (target n f w) = eval w (diff D f) / w^n := by
  have he : target n f w * w^n = eval w f := div_mul_cancel₀ _ (pow_ne_zero n hz)
  have hc := critical_identity hw
  have ht := congrArg D he
  rw [← he] at hc
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
    diff_eval] at ht
  apply (eq_div_iff (pow_ne_zero n hz)).mpr
  cases n with
  | zero => simp at hc ht; simp [ht,hc.resolve_left hz]
  | succ l =>
    rw [pow_succ] at hc
    have hh : eval w (derivative f) = ((l+1:ℕ):M) * target (l+1) f w * w^l := by
      apply mul_left_cancel₀ hz
      rw [hc]
      ring
    rw [Nat.succ_sub_one,hh] at ht
    linear_combination ht

namespace Family
variable [CharZero M] (h : Family k n m f)
include h

theorem critical_ne (hw : (critical n f).IsRoot w) : w ≠ 0 :=
  fun hz => h.critical_zero (by subst w;exact hw)

theorem critical_not_root (hw : (critical n f).IsRoot w) : eval w f ≠ 0 := by
  intro he
  have hc := critical_identity hw
  rw [he,mul_zero] at hc
  have ht := (one_lt_rootMultiplicity_iff_isRoot h.monic.ne_zero).mpr
    ⟨he,(mul_eq_zero.mp hc).resolve_left (h.critical_ne hw)⟩
  rw [h.simple_input he] at ht
  exact lt_irrefl _ ht

theorem target_ne (hw : (critical n f).IsRoot w) : target n f w ≠ 0 :=
  div_ne_zero (h.critical_not_root hw) (pow_ne_zero n (h.critical_ne hw))

theorem detect_speed [IsAlgClosed M]
    (hd : ∀ w, (critical n f).IsRoot w → D (target n f w) = 0) : D = 0 := by
  apply h.detect
  intro a ha
  have hh := hd a ha
  rw [speed D ha (h.critical_ne ha),div_eq_zero_iff] at hh
  exact hh.resolve_right (pow_ne_zero n (h.critical_ne ha))

end Family

end Septic.Motions
