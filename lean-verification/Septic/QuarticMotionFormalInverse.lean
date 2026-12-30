import Septic.QuarticMotionCenterSystem
import Septic.QuarticMotionTenTangent

/-! Записка 62. §6. Формальное обращение шести центрированных значений. -/
namespace Septic.QuarticMotion
open Finset MvPolynomial
open scoped Classical
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {J : Ideal A}
variable {q : Label → k} {p : Fin 3 → k} {u : k}
variable {x : Slot → A} {y : Label → A}

theorem system_center (hq : inputEquations (pack q p))
    (he : quartic (p 0) (p 1) (p 2) = factor q - Polynomial.C u) :
    polySystem (tenEquations k) (algebraMap k A ∘ pack q p) = targetValues 0 := by
  have hb : polySystem (tenEquations k) (pack q p) = targetValues 0 := by
    rw [evaluate_ten]
    exact (system_iff rfl).mpr ⟨hq,centered_at he⟩
  funext i
  have hh := aeval_constants (A:=A) (pack q p) (tenEquations k i)
  change polySystem (tenEquations k) (algebraMap k A ∘ pack q p) i =
    algebraMap k A (polySystem (tenEquations k) (pack q p) i) at hh
  rw [hh,hb]
  rcases i with i|i
  · by_cases hi : i = 0 <;> simp [targetValues,pack,hi]
  simp [targetValues,pack]

theorem near_target (h : inside J y) : inside J (targetValues 0 - targetValues y) := by
  rintro (i|i)
  · by_cases hi : i = 0
    · simp [targetValues,pack,hi]
    simpa [targetValues,pack,hi] using J.neg_mem (h i)
  simp [targetValues,pack]

variable [CharZero k]

set_option maxHeartbeats 600000 in
theorem formal_inverse (hq : inputEquations (pack q p))
    (hn : ∀ i, q i ≠ 0) (hc : (univ.image q).card = 4)
    (he : quartic (p 0) (p 1) (p 2) = factor q - Polynomial.C u)
    (hj : IsNilpotent J) (hy : inside J y) (hz : y 0 = 0) :
    ∃! x : Slot → A, inside J (x-algebraMap k A ∘ pack q p) ∧
      inputEquations x ∧ centeredOutput x = y := by
  have ht := polynomial_inverse (ten_tangent hn hc he) hj (y:=targetValues y)
    (by rw [system_center hq he];exact near_target hy)
  simpa only [evaluate_ten,system_iff hz] using ht

end Septic.QuarticMotion
