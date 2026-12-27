import Septic.QuarticShift
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 47. Существование конечного простого корня
и переход к кубическому уравнению на общей карте. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {Q : Quartic M} {r : M}
open Polynomial

theorem quartic_root [IsAlgClosed M] (h : jDen Q ≠ 0) : ∃ r, quarticAt Q r = 0 := by
  let P := C (Q 0) + C (Q 1) * X + C (Q 2)*X^2 + C (Q 3)*X^3 + C (Q 4)*X^4
  have hn : P.degree ≠ 0 := by
    intro he
    have hc (i : ℕ) (hi : 0 < i) : P.coeff i = 0 :=
      by rw [eq_C_of_degree_le_zero he.le,coeff_C,if_neg hi.ne']
    have he' := And.intro (hc 2 (by decide)) (And.intro (hc 3 (by decide)) (hc 4 (by decide)))
    simp [P,coeff_C_mul,coeff_X_pow] at he'
    apply h
    simp [jDen,invariantI,invariantJ,he'.1,he'.2.1,he'.2.2]
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root P hn
  exact ⟨r,by simpa [IsRoot,P,quarticAt] using hr⟩

def cubicChart (Q : Quartic R) (r : R) := flipQ (shiftQ Q r)

theorem cubic_top (hr : quarticAt Q r = 0) : cubicChart Q r 4 = 0 := hr

theorem cubic_third (h : jDen Q ≠ 0) (hr : quarticAt Q r = 0) :
    cubicChart Q r 3 ≠ 0 := quartic_simple h hr

theorem cubic_den (Q : Quartic R) (r : R) : jDen (cubicChart Q r) = jDen Q := by
  rw [cubicChart,flip_den,shift_den]

theorem cubic_j (Q : Quartic M) (r : M) : jInvariant (cubicChart Q r) = jInvariant Q := by
  rw [jInvariant,cubic_den,cubicChart,flip_I,shift_I]; rfl

theorem cubic_value (Q : Quartic M) {x r : M} (h : x-r ≠ 0) :
    quarticAt (cubicChart Q r) (x-r)⁻¹ = (x-r)⁻¹ ^ 4 * quarticAt Q x := by
  rw [cubicChart,flip_eval _ (inv_ne_zero h),shift_eval,inv_inv,add_sub_cancel]

end Septic.Diagram
