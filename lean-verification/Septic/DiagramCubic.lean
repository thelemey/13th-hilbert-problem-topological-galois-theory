import Septic.DiagramPencil
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.ComputeDegree

/-! Записка 47. Кубика пучка в произвольной характеристике.
Старший коэффициент равен определителю второго образующего. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R]
open Polynomial

def slope (A B : Form R) : R :=
  determinant ![B 0,A 1,A 2] + determinant ![A 0,B 1,A 2] + determinant ![A 0,A 1,B 2]

noncomputable def cubic (U V : Form R) : R[X] :=
  C (determinant V) * X^3 + C (slope V U) * X^2 + C (slope U V) * X + C (determinant U)

set_option maxHeartbeats 600000 in
theorem cubic_eval (U V : Form R) (z : R) :
    (cubic U V).eval z = determinant (member U V z) := by
  simp [cubic,slope,determinant,member,normal]
  ring

theorem cubic_degree (U V : Form R) (h : determinant V ≠ 0) : (cubic U V).natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem cubic_lead (U V : Form R) (h : determinant V ≠ 0) :
    (cubic U V).leadingCoeff = determinant V := by
  rw [leadingCoeff,cubic_degree _ _ h]
  simp [cubic,coeff_X_pow]

set_option maxHeartbeats 500000 in
theorem cubic_slope (U V : Form R) (z : R) :
    (derivative (cubic U V)).eval z = slope (member U V z) V := by
  simp [cubic,derivative_mul,derivative_pow,slope,determinant,member,normal]
  ring

end Septic.Diagram
