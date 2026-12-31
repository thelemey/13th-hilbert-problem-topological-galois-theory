import Septic.CurveIndexArcResidual
import Mathlib.Tactic.FieldSimp

/-! Записка 04. §2, лемма 3. У вспомогательного многочлена четвёртой степени нет нетривиальных аффинных симметрий. -/
namespace Septic.CurveIndex
open Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {F : Type} [Field F] {a b d : F}

def remQuartic (t : R) : R := t^4 + 3*t^3 + 6*t^2 + 10*t
def shiftedQuartic (t : R) : R := t^4 + 42*t^2 + 280*t

theorem rem_identity (t z : R) : remQuartic z - remQuartic t = (z-t) * remCubic t z := by
  unfold remQuartic remCubic
  ring

theorem shift_identity (t : R) :
    shiftedQuartic (4*t+3) = 256 * remQuartic t + 1299 := by
  unfold shiftedQuartic remQuartic
  ring

theorem shift_rigid [CharZero F] (ha : a ≠ 0)
    (h : ∀ t : F, shiftedQuartic (a*t+d) = shiftedQuartic t) : a = 1 ∧ d = 0 := by
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h (-1)
  have h₄ := h (-2)
  unfold shiftedQuartic at h₁ h₂ h₃ h₄
  have hd : d = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (48:F) ≠ 0 by norm_num) (pow_ne_zero 3 ha))
    linear_combination h₂ - h₄ - 2*h₁ + 2*h₃
  subst d
  refine ⟨?_,rfl⟩
  apply mul_left_cancel₀ (show (560:F) ≠ 0 by norm_num)
  linear_combination h₁ - h₃

theorem rem_rigid [CharZero F] (ha : a ≠ 0)
    (h : ∀ t : F, remQuartic (a*t+b) = remQuartic t) : a = 1 ∧ b = 0 := by
  have he (z : F) : shiftedQuartic (a*z+(4*b+3-3*a)) = shiftedQuartic z := by
    obtain ⟨t,rfl⟩ : ∃ t : F, 4*t+3 = z := ⟨(z-3)/4,by ring⟩
    rw [show a*(4*t+3)+(4*b+3-3*a) = 4*(a*t+b)+3 by ring,shift_identity,shift_identity,h]
  obtain ⟨ha',hb⟩ := shift_rigid ha he
  subst a
  exact ⟨rfl,by linear_combination hb / 4⟩

end Septic.CurveIndex
