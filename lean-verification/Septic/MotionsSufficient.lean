import Septic.MotionsCross
import Septic.MotionsFromCurve
import Septic.SepticGroup

/-! Записка 61. §7. Положительность аффинного ранга и достаточность понижения до двух на полном этапе. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}
variable {E : Type} [Field E] [Algebra E M] {x : Label → M} {U g : E[X]}

theorem full_polynomial [IsAlgClosed k] [Algebra k E] [IsScalarTower k E M]
    [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M)) (hπ : PermutesSeven π x)
    (hx : Function.Injective x) (hp : 0 < U.natDegree) (hl : U.natDegree < 7)
    {i j : Label} (hij : i ≠ j) :
    Function.Injective (labels x U) ∧ 0 < affRank k (labels x U) i j ∧
    (affRank k (labels x U) i j ≤ 2 → HasCompression k π) := by
  have hi : Function.Injective (labels x U) :=
    separates (show Realizes E x from fun g => ⟨π g,hπ g⟩) hx hp hl
  have he : PermutesSeven π (labels x U) := by
    intro g l
    rw [labels,labels,← hπ g l,aeval_algHom_apply]
  exact ⟨hi,affine_full π he hi (hi.ne hij.symm)⟩

end Septic.Motions
