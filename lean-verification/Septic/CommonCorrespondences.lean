import Septic.CorrespondenceFactors
import Septic.CommonClasses

/-! Записка 49, §§4–7. Усиление на той же подготовке без расширения поля. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}
variable {K D : IntermediateField k M} {L : IntermediateField K M}
    [IsAlgClosed M] [CharZero k] [CharZero M]
open ConstantCurve Pic

def CommonCorrespondences {K : IntermediateField k M} (L : IntermediateField K M)
    (E D : IntermediateField k M) {x t : Label → M} {U W : Form M} {z : Row M}
    (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∃ R : IntermediateField E M, FullStage L (R.restrictScalars k) ∧
    FiniteDimensional E R ∧ Module.finrank E R ≤ 48 ∧
    (∀ i, z i ∈ R) ∧ (∀ i, familyJ U W z i ∈ R) ∧
    let A := (stageField L (R.restrictScalars k)).restrictScalars k
    D ≤ A ∧ A.FG ∧ DefinedBlocks A h hx ∧ FiberEstimates D A h hx ∧
      CorrespondenceFactors D A h hx

omit [IsAlgClosed M] [CharZero k] in
theorem CommonCorrespondences.fiber {h : RegularPencil x t U W z} {hx : RootLabels a b c x}
    (hc : CommonCorrespondences L E D h hx) : CommonFiber L E D h hx := by
  obtain ⟨R,hR,hf,hb,hz,hm,hl,ha,hd,hs,_⟩ := hc
  exact ⟨R,hR,hf,hb,hz,hm,hl,ha,hd,hs⟩

theorem Prepared.common_correspondences (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hD : D.FG)
    (hc : CommonFiber L E D h.regular hx) : CommonCorrespondences L E D h.regular hx := by
  obtain ⟨R,hR,hf,hb,hz,hj,hl,ha,hu,hs⟩ := hc
  exact ⟨R,hR,hf,hb,hz,hj,hl,ha,hu,hs,h.correspondence_factors hx hm hd hD hs⟩

end Septic.Diagram
