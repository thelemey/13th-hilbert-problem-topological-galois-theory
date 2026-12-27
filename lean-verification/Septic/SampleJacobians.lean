import Septic.SampleInvariants
import Septic.DiagramJacobians
import Septic.ChartMatch

/-! Записка 47. Перенос трёх основных и девяти смешанных
определителей из конечного поля в общее семейство. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M]

def familyS (d : Fin 3 → Derivation k M M) (U W : Form M) (z : Row M) : Form M :=
  fun i => kernelVector d (member U W (z i))

def familyR (d : Fin 3 → Derivation k M M) (U W : Form M) (z : Row M) : Form M :=
  fun i => kernelVector d (transpose (member U W (z i)))

def jacobian (d : Fin 3 → Derivation k M M) (y : Row M) : Form M :=
  fun i => gradientRow d (y i)

structure NonzeroJacobians (d : Fin 3 → Derivation k M M) (U W : Form M) (z : Row M) : Prop where
  j : determinant (jacobian d (familyJ U W z)) ≠ 0
  s : determinant (familyS d U W z) ≠ 0
  r : determinant (familyR d U W z) ≠ 0
  mixed : ∀ i l n, i ≠ l →
    determinant ![gradientRow d (familyJ U W z i),gradientRow d (familyJ U W z l),
      gradientRow d (familyMu U W z n)] ≠ 0

end Septic.Diagram

namespace Septic.Diagram.Sample
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M}
    {U W : Form M} {z : Row M}

theorem BranchesAt.jacobians (h : BranchesAt V j d U W z) (hp : PencilAt V j d x T U W) :
    NonzeroJacobians d U W z := by
  have hj (i) := (h.j_match hp i).gradient
  refine ⟨RowReduces.det_ne (B := gradient jValues) hj ?_,
    RowReduces.det_ne (V := V) (j := j) (B := kernelRows sCoords) ?_ ?_,
    RowReduces.det_ne (V := V) (j := j) (B := kernelRows rCoords) ?_ ?_,?_⟩
  · rw [determinants.1]; decide +kernel
  · exact fun i => ((h.member_data hp i).chart_data (s_chart i)).2.2
  · rw [determinants.2.1]; decide +kernel
  · exact fun i => ((h.member_data hp i).transposed.chart_data (r_chart i)).2.2
  · rw [determinants.2.2]; decide +kernel
  · exact fun i l n hil => (hj i).mixed (hj l) (h.mu_match hp n).gradient (minors_ne i l n hil)

end Septic.Diagram.Sample
