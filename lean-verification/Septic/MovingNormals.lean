import Septic.MovingDerivatives
import Septic.MappedPencil

/-! Записка 47. Сопоставление нормалей и определителей Якоби
при переходе к ненулевым скоростям. -/
namespace Septic.Diagram
variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    [Algebra M N] {d : Fin 3 → Derivation k M M}
    {δ : Fin 3 → Derivation k N N} {v : Label → N} {a b c u : M}
    {x T : Label → M} {U W : Form M} {z : Row M}

def RowLift {M N : Type} [Field M] [Field N] [Algebra M N]
    (v : Label → N) (y : Row N) (x : Row M) := ∀ i, AtRest v (y i) (x i)

variable {r s : Row M} {p q : Row N}

theorem RowLift.normal (h : RowLift v p r) (g : RowLift v q s) :
    RowLift v (Diagram.normal p q) (Diagram.normal r s) := by
  intro i
  fin_cases i
  · exact ((h 1).mul (g 2)).sub ((h 2).mul (g 1))
  · exact ((h 2).mul (g 0)).sub ((h 0).mul (g 2))
  · exact ((h 0).mul (g 1)).sub ((h 1).mul (g 0))

theorem RowLift.pair (h : RowLift v p r) (g : RowLift v q s) :
    AtRest v (pairing p q) (pairing r s) :=
  (((h 0).mul (g 0)).add ((h 1).mul (g 1))).add ((h 2).mul (g 2))

theorem lift_det {B : Form N} (h : ∀ i, RowLift v (B i) (U i)) :
    AtRest v (determinant B) (determinant U) :=
  (h 0).pair ((h 1).normal (h 2))

theorem GradientLift.kernel (g : GradientLift d δ v) (A : Form M) :
    RowLift v (kernelVector δ (mapForm (algebraMap M N) A)) (kernelVector d A) := by
  rw [kernelVector,kernelVector,← chart_map,← chart_map]
  apply RowLift.normal
  · exact g _
  · exact g _

theorem GradientLift.moduleJ (g : GradientLift d δ v) (U W : Form M) (z : Row M) (i : Fin 3) :
    let φ := algebraMap M N
    RowLift v (jacobian δ (familyJ (mapForm φ U) (mapForm φ W) (φ ∘ z)) i)
      (jacobian d (familyJ U W z) i) := by
  intro φ
  rw [jacobian,← map_familyJ]
  exact g _

theorem GradientLift.moduleMu (g : GradientLift d δ v) (U W : Form M) (z : Row M) (i : Fin 3) :
    let φ := algebraMap M N
    RowLift v (gradientRow δ (familyMu (mapForm φ U) (mapForm φ W) (φ ∘ z) i))
      (gradientRow d (familyMu U W z i)) := by
  intro φ
  rw [← map_familyMu]
  exact g _

end Septic.Diagram
