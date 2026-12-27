import Septic.HamiltonMoments

/-! Записка 44, §3. Устранение значения на блоке из r одинаковых точек.
Используем моменты без деления, что позволит работать с многочленом от полюса. -/
namespace Septic
variable {M : Type} [Field M]

theorem block_second {k r A B v : M} (h : k+r = 7)
    (h₂ : 7*(B+r*v^2) = (A+r*v)^2) :
    r*(k*v-A)^2 = -7*(k*B-A^2) := by
  rw [show r = 7-k by linear_combination h] at *
  linear_combination k*h₂

theorem block_third {k r A B C v : M} (h : k+r = 7)
    (h₂ : 7*(B+r*v^2) = (A+r*v)^2) (h₃ : 49*(C+r*v^3) = (A+r*v)^3) :
    r*(k+2*r)*(k*v-A)^3 = -49*(k^2*C-3*k*A*B+2*A^3) := by
  rw [show r = 7-k by linear_combination h] at *
  linear_combination k^2*h₃ - 21*k*A*h₂

def obstruction {R : Type} [CommRing R] (k r A B C : R) : R :=
  7*r*(k^2*C-3*k*A*B+2*A^3)^2 + (k+2*r)^2*(k*B-A^2)^3

theorem block_obstruction [CharZero M] {k r A B C v : M} (h : k+r = 7)
    (h₂ : 7*(B+r*v^2) = (A+r*v)^2) (h₃ : 49*(C+r*v^3) = (A+r*v)^3) :
    obstruction k r A B C = 0 := by
  have h₄ := congrArg (fun x : M => x^3) (block_second h h₂)
  have h₆ := congrArg (fun x : M => x^2) (block_third h h₂ h₃)
  dsimp only at h₄ h₆
  unfold obstruction
  linear_combination ((k+2*r)^2*h₄-r*h₆)/343

end Septic
