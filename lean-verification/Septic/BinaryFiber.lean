import Septic.SmoothProjective

/-! Записка 47. Нулевой дискриминант бинарной квадрики означает
двойной корень в конечной части или на бесконечности. У гладкой
диаграммы слой из критической точки другой стрелки прост. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {A : Form M} {x t r : M}

def binaryDisc (f : Row R) := f 1 ^ 2 - 4 * f 0 * f 2

def doublePoint (f : Row M) (x : M) := quad f x = 0 ∧ f 1 + 2*x*f 2 = 0

def doubleInfinity (f : Row M) := f 2 = 0 ∧ f 1 = 0

theorem binary_disc_iff [CharZero M] (f : Row M) :
    binaryDisc f = 0 ↔ doubleInfinity f ∨ ∃ x, doublePoint f x := by
  constructor
  · intro h
    unfold binaryDisc at h
    by_cases hn : f 2 = 0
    · refine Or.inl ⟨hn,?_⟩
      simpa [hn] using h
    · refine Or.inr ⟨-f 1 / (2*f 2),?_,?_⟩
      · unfold quad
        field_simp
        linear_combination -h
      · field_simp
        ring
  · rintro (⟨he,hf⟩|⟨x,he,hf⟩)
    · simp [binaryDisc,he,hf]
    · unfold quad at he
      unfold binaryDisc
      linear_combination (f 1 - 2*x*f 2) * hf - 4*f 2*he + 4*x*f 2*hf

def horizontalFiber (A : Form R) (t : R) : Row R := fun i => quad (A i) t

theorem fiber_smooth [CharZero M] (h : SmoothDiagram A)
    (hf : ∀ x, atPair A x t = 0 → alongT A x t = 0)
    (hi : atPair (flipX A) 0 t = 0 → alongT (flipX A) 0 t = 0) :
    binaryDisc (horizontalFiber A t) ≠ 0 := by
  intro he
  rcases (binary_disc_iff _).mp he with ⟨hv,hw⟩|⟨x,hx,hd⟩
  · have hh : atPair (flipX A) 0 t = 0 := by
      rw [atPair_rows]
      simpa [quad,flipX,horizontalFiber] using hv
    have hz := (h.horizontal 0 t hh).resolve_right (not_not.mpr (hi hh))
    apply hz
    simpa [alongX,alongT,specialize,transpose,flipX,quad,horizontalFiber] using hw
  · have hh : atPair A x t = 0 := by rw [atPair_rows]; exact hx
    have hz := (h.finite x t hh).resolve_right (not_not.mpr (hf x hh))
    exact hz hd

end Septic.Diagram
