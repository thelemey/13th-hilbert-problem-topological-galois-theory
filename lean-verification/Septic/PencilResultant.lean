import Septic.TwoLeading

/-! Записка 47. Из двух уравнений бистепени (2,2) получается
результант степени не выше восьми. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R]
open Polynomial

noncomputable def columnPoly (U : Form R) (i : Fin 3) : R[X] :=
  C (U 0 i) + C (U 1 i)*X + C (U 2 i)*X^2

noncomputable def minorsPoly (U W : Form R) := normal (columnPoly U) (columnPoly W)

noncomputable def eliminant (U W : Form R) : R[X] :=
  (minorsPoly U W 1)^2 - minorsPoly U W 0 * minorsPoly U W 2

theorem column_top (U : Form R) (i : Fin 3) :
    LeadingTwo (columnPoly U i) 1 (U 2 i) (U 1 i) := by
  constructor
  · unfold columnPoly; compute_degree!
  · simp [columnPoly,coeff_X_pow]
  · simp [columnPoly,coeff_X_pow]

theorem minor_top (U W : Form R) (i : Fin 3) :
    LeadingTwo (minorsPoly U W i) 3 (normal (U 2) (W 2) i)
      ((normal (U 1) (W 2) + normal (U 2) (W 1)) i) := by
  have hh (a b : Fin 3) := ((column_top U a).mul (column_top W b)).sub
    ((column_top U b).mul (column_top W a))
  fin_cases i
  · convert hh 1 2 using 1; simp [normal]; ring
  · convert hh 2 0 using 1; simp [normal]; ring
  · convert hh 0 1 using 1; simp [normal]; ring

theorem eliminant_top (U W : Form R) :
    LeadingTwo (eliminant U W) 7 (baseResultant U W) (nextResultant U W) := by
  have hh := ((minor_top U W 1).mul (minor_top U W 1)).sub
    ((minor_top U W 0).mul (minor_top U W 2))
  unfold eliminant baseResultant nextResultant
  simp only [pow_two]
  convert hh using 1
  ring

theorem eliminant_eval (U W : Form R) (x : R) :
    let n := normal (specialize U x) (specialize W x)
    (eliminant U W).eval x = n 1^2 - n 0*n 2 := by
  simp [eliminant,minorsPoly,normal,columnPoly,specialize,quad,transpose]

end Septic.Diagram
