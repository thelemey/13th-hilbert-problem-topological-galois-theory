import Septic.DiagramPencil

/-! Записка 47. Дискриминант уравнения по второй переменной
и формулы для инвариантов с очищенными знаменателями. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R]

abbrev Quartic (R : Type) := Fin 5 → R

def convolution (a b : Row R) : Quartic R :=
  ![a 0*b 0, a 0*b 1 + a 1*b 0, a 0*b 2 + a 1*b 1 + a 2*b 0,
    a 1*b 2 + a 2*b 1, a 2*b 2]

def branchQuartic (A : Form R) : Quartic R :=
  let B := transpose A
  fun i => convolution (B 1) (B 1) i - 4 * convolution (B 0) (B 2) i

def invariantI (Q : Quartic R) : R := 12*Q 0*Q 4 - 3*Q 1*Q 3 + Q 2^2

def invariantJ (Q : Quartic R) : R := 72*Q 0*Q 2*Q 4 + 9*Q 1*Q 2*Q 3 -
  27*Q 0*Q 3^2 - 27*Q 1^2*Q 4 - 2*Q 2^3

def jDen (Q : Quartic R) : R := 4*invariantI Q ^ 3 - invariantJ Q ^ 2

def quarticAt (Q : Quartic R) (x : R) : R :=
  Q 0 + Q 1*x + Q 2*x^2 + Q 3*x^3 + Q 4*x^4

def quarticD (Q : Quartic R) (x : R) : R := Q 1 + 2*Q 2*x + 3*Q 3*x^2 + 4*Q 4*x^3

def quarticDD (Q : Quartic R) (x : R) : R := 2*Q 2 + 6*Q 3*x + 12*Q 4*x^2

def quarticHessian (Q : Quartic R) (x : R) : R :=
  4 * quarticAt Q x * quarticDD Q x - 3 * quarticD Q x ^ 2

def muDen (Q : Quartic R) (x : R) := invariantI Q * quarticAt Q x ^ 2

theorem quartic_discriminant (A : Form R) (x : R) :
    quarticAt (branchQuartic A) x =
      specialize A x 1 ^ 2 - 4 * specialize A x 0 * specialize A x 2 := by
  simp [quarticAt,branchQuartic,convolution,specialize,quad,transpose]
  ring

end Septic.Diagram
