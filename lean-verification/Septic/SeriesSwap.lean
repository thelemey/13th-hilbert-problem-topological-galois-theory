import Septic.SeriesBranches
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Инволюция s ↦ -s меняет местами две ветви над нулём.
Их различает коэффициент при s. -/
namespace Septic.Curve
open PowerSeries

variable {k : Type} [Field k] {m : ℕ}

theorem flip_involutive (a : k⟦X⟧) : evalNegHom (evalNegHom a) = a := by
  simp [evalNegHom,rescale_rescale,rescale_one]

theorem flip_constant (a : k⟦X⟧) : constantCoeff (evalNegHom a) = constantCoeff a := by
  simp only [← coeff_zero_eq_constantCoeff_apply,evalNegHom,coeff_rescale,pow_zero,one_mul]

theorem flip_root {a : k⟦X⟧} (h : a^(m+2) - a^2 + X^2 = 0) :
    evalNegHom a^(m+2) - evalNegHom a^2 + X^2 = 0 := by
  simpa only [map_add,map_sub,map_pow,evalNegHom_X,neg_sq,map_zero] using congrArg evalNegHom h

theorem ramified (k : Type) [Field k] [CharZero k] (hm : 0 < m) :
    ∃ b : k⟦X⟧, b^(m+2) - b^2 + X^2 = 0 ∧ constantCoeff b = 0 ∧ evalNegHom b ≠ b := by
  obtain ⟨v,hv,hc⟩ := inverse_branch k hm
  have hu : IsUnit v := isUnit_iff_constantCoeff.mpr (hc.symm ▸ isUnit_one)
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv'.mp hu
  let b := X*y
  have he : b*v = X := by rw [show b = X*y by rfl,mul_assoc,hy,mul_one]
  have hn : b ≠ 0 := by
    intro hz
    exact X_ne_zero (R := k) (he.symm.trans (by rw [hz,zero_mul]))
  refine ⟨b,?_,by simp [b],?_⟩
  · have hq : b^m - 1 + v^2 = 0 := by
      apply mul_right_cancel₀ (pow_ne_zero m hu.ne_zero)
      rw [add_mul,sub_mul,← mul_pow,he,zero_mul,one_mul]
      rw [pow_add] at hv
      convert hv using 1
      ring
    rw [← he,mul_pow,pow_add]
    calc
      _ = b^2 * (b^m - 1 + v^2) := by ring
      _ = 0 := by rw [hq,mul_zero]
  · intro hx
    have hg := congrArg evalNegHom he
    rw [map_mul,hx,evalNegHom_X,← he,← mul_neg] at hg
    have hh := congrArg constantCoeff (mul_left_cancel₀ hn hg)
    rw [flip_constant,map_neg,hc] at hh
    norm_num at hh

end Septic.Curve
