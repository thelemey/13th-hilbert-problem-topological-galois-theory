import Septic.QuarticChart

/-! Записка 47. Уравнение бистепени (2,2) как двойное накрытие
прямой. Вычисление частных производных и дискриминанта. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {A : Form M} {x t r : M}

def alongT (A : Form R) (x t : R) := specialize A x 1 + 2 * t * specialize A x 2

def alongX (A : Form R) (x t : R) := alongT (transpose A) t x

def columnD (A : Form R) (x : R) (l : Fin 3) := A 1 l + 2 * x * A 2 l

theorem cover_equation (A : Form R) (x t : R) :
    quarticAt (branchQuartic A) x = alongT A x t ^ 2 - 4*specialize A x 2*atPair A x t := by
  rw [quartic_discriminant,alongT,atPair,quad]
  ring

theorem alongX_eq (A : Form R) (x t : R) : alongX A x t = quad (columnD A x) t := by
  simp [alongX,alongT,quad,specialize,transpose,columnD]
  ring

theorem branch_derivative (A : Form R) (x : R) :
    quarticD (branchQuartic A) x = 2*specialize A x 1 * columnD A x 1 -
      4*(specialize A x 2 * columnD A x 0 + specialize A x 0 * columnD A x 2) := by
  simp [branchQuartic,convolution,transpose,quarticD,specialize,quad,columnD]
  ring

theorem cover_derivative (A : Form R) (x t : R) :
    quarticD (branchQuartic A) x =
      2 * alongT A x t * (columnD A x 1 + 2*t*columnD A x 2) -
      4 * (specialize A x 2 * alongX A x t + columnD A x 2 * atPair A x t) := by
  rw [branch_derivative,alongT,alongX_eq,atPair,quad,quad]
  ring

def AffineSmooth (A : Form M) :=
  ∀ x t, atPair A x t = 0 → alongX A x t ≠ 0 ∨ alongT A x t ≠ 0

theorem affine_smooth (h : jDen (branchQuartic A) ≠ 0) : AffineSmooth A := by
  intro x t he
  by_contra! hh
  have hr : quarticAt (branchQuartic A) x = 0 := by
    simp [cover_equation A x t,he,hh.2]
  apply quartic_simple h hr
  simp [cover_derivative A x t,he,hh.1,hh.2]

end Septic.Diagram
