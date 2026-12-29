import Septic.DiagramParameters
import Septic.DiagramCover

/-! Записка 49, §6. Ограничение второго члена пучка на двойное
накрытие без деления на старший коэффициент квадратного уравнения.
Норма ограничения совпадает с результантом с точностью до константы. -/
namespace Septic.Diagram.PencilNorm
variable {R : Type} [CommRing R] {M : Type} [Field M]
    {A W : Form M} {x t : Label → M} {r s : M}

def evenPart (h k a b e f g : R) :=
  ((h+2*k^2)*b+2*h*k*a)*e + (-2*h*a-k*b)*f + (b-2*k*a)*g

def oddPart (h k e f g : R) := h*e+k*f-g

theorem norm_identity (h k a b e f g : R) :
    let c := h*a+k*b
    let d := b^2-4*a*c
    evenPart h k a b e f g ^ 2 - d*oddPart h k e f g ^ 2 =
      4*(h+k^2)*((c*e-a*g)^2-(b*g-c*f)*(a*f-b*e)) := by
  dsimp only [evenPart,oddPart]
  ring

theorem restriction_identity (h k a b e f g s : R) :
    let c := h*a+k*b
    evenPart h k a b e f g + (b+2*s*c)*oddPart h k e f g =
      -2*(f*h+g*h*s+g*k)*(a+b*s+c*s^2) +
      2*(a*h^2*s+a*h*k+b*h*k*s+b*h+b*k^2)*(e+f*s+g*s^2) := by
  dsimp only [evenPart,oddPart]
  ring

def alpha (A : Form M) := -chart A 0
def beta (A : Form M) := -chart A 1

theorem scalar_ne [CharZero M] (h : DiagramAt x t A) : 4*(alpha A + beta A^2) ≠ 0 := by
  apply mul_ne_zero (by norm_num)
  have hn := h.right.1
  intro he
  apply h.right.2
  change -(rowNormal A 0/rowNormal A 2) + (-(rowNormal A 1/rowNormal A 2))^2 = 0 at he
  field_simp at he
  linear_combination he

theorem last (h : DiagramAt x t A) (r : M) :
    specialize A r 2 = alpha A * specialize A r 0 + beta A * specialize A r 1 := by
  rw [h.specialized,alpha,beta]
  ring

def evenValue (A W : Form M) (r : M) :=
  evenPart (alpha A) (beta A) (specialize A r 0) (specialize A r 1)
    (specialize W r 0) (specialize W r 1) (specialize W r 2)

def oddValue (A W : Form M) (r : M) :=
  oddPart (alpha A) (beta A) (specialize W r 0) (specialize W r 1) (specialize W r 2)

theorem vanishes (h : DiagramAt x t A) (ha : atPair A r s = 0) (hw : atPair W r s = 0) :
    evenValue A W r + alongT A r s*oddValue A W r = 0 := by
  unfold evenValue alongT oddValue
  rw [last h,restriction_identity]
  unfold atPair quad at ha hw
  rw [last h] at ha
  rw [ha,hw,mul_zero,mul_zero,add_zero]

theorem norm (h : DiagramAt x t A) (W : Form M) (r : M) :
    evenValue A W r ^ 2 - quarticAt (branchQuartic A) r * oddValue A W r ^ 2 =
      4*(alpha A+beta A^2)*(eliminant A W).eval r := by
  rw [quartic_discriminant,last h,eliminant_eval,evenValue,oddValue,norm_identity]
  simp [normal,last h]

end Septic.Diagram.PencilNorm
