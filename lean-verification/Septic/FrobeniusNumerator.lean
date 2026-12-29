import Septic.FrobeniusWeights

/-! Записка 54. §5. Сумма строки в формуле для дифференциалов на кривой пар. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety
open scoped Classical
variable {R : Type} [Field R] {z : Label → R} {l s : R}

def numerator (y z : R) := (y-z)*topCubic (y+z) (y*z)

noncomputable def rowPoly (y : R) :=
  (C y-X)*((C y+X)^2-(C y+X)^3+(7*(C y+X)-6)*(C y*X))

theorem row_eval (y z : R) : aeval z (rowPoly y) = numerator y z := by
  simp [rowPoly,numerator,topCubic]

theorem row_bound (y : R) : (rowPoly y).natDegree < 6 := by
  unfold rowPoly
  compute_degree!

theorem weight_row (hi : Function.Injective z) (hp : sevenPolynomial z = poly l s) (y : R) :
    ∑ i, numerator y (z i) / velocity l (z i) = 0 := by
  simpa only [row_eval] using weights hi hp (rowPoly y) (row_bound y)

end Septic.Frobenius
