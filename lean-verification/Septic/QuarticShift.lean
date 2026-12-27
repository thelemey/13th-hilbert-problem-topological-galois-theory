import Septic.QuarticValues
import Mathlib.Tactic.Ring

/-! Записка 47. Сдвиг аргумента и обращение бинарной квартики.
Простой корень можно перенести на бесконечность, не меняя I и J. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {Q : Quartic M} {r : M}

def shiftQ (Q : Quartic R) (r : R) : Quartic R :=
  ![quarticAt Q r,quarticD Q r,Q 2 + 3*Q 3*r + 6*Q 4*r^2,Q 3 + 4*Q 4*r,Q 4]

def flipQ (Q : Quartic R) : Quartic R := ![Q 4,Q 3,Q 2,Q 1,Q 0]

theorem shift_eval (Q : Quartic R) (r x : R) :
    quarticAt (shiftQ Q r) x = quarticAt Q (r+x) := by
  simp [shiftQ,quarticAt,quarticD]
  ring

theorem shift_I (Q : Quartic R) (r : R) :
    invariantI (shiftQ Q r) = invariantI Q := by
  simp [invariantI,shiftQ,quarticAt,quarticD]
  ring

set_option maxHeartbeats 600000 in
theorem shift_J (Q : Quartic R) (r : R) :
    invariantJ (shiftQ Q r) = invariantJ Q := by
  simp [invariantJ,shiftQ,quarticAt,quarticD]
  ring

theorem flip_I (Q : Quartic R) : invariantI (flipQ Q) = invariantI Q := by
  simp [invariantI,flipQ]
  ring

theorem flip_J (Q : Quartic R) : invariantJ (flipQ Q) = invariantJ Q := by
  simp [invariantJ,flipQ]
  ring

theorem shift_den (Q : Quartic R) (r : R) : jDen (shiftQ Q r) = jDen Q := by
  rw [jDen,shift_I,shift_J]; rfl

theorem flip_den (Q : Quartic R) : jDen (flipQ Q) = jDen Q := by
  rw [jDen,flip_I,flip_J]; rfl

theorem flip_eval (Q : Quartic M) {x : M} (h : x ≠ 0) :
    quarticAt (flipQ Q) x = x^4 * quarticAt Q x⁻¹ := by
  simp [quarticAt,flipQ]
  field_simp
  ring

theorem quartic_simple (h : jDen Q ≠ 0) (hr : quarticAt Q r = 0) : quarticD Q r ≠ 0 := by
  intro hd
  apply h
  rw [← shift_den Q r]
  simp [jDen,invariantI,invariantJ,shiftQ,hr,hd]
  ring

end Septic.Diagram
