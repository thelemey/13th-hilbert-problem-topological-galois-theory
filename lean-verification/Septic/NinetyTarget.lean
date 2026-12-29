import Septic.NinetyRigid
import Septic.NinetyTowerZero

/-! Записка 52. Для любой полученной диаграммы поле двойных отношений восстанавливает всё поле выбранной кривой. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E C D : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c : Ω} {B : Quarter.Frame Ω} {l : k}

variable [IsGalois K L]

omit [CharZero k] [IsAlgClosed k] in
theorem Solution.seven (hs : Solution L x t B)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : ∀ i, (X i).val = x i) (hx : Function.Injective x) :
    SevenOver (coordinates K (branchQuad B)) (crossField k t) := by
  have ht : Function.Injective t := fun _ _ he =>
    hs.normal.distinct (congrArg (fun z => z^2) he)
  exact seven_over ρ X hp hX hx ht (hs.paired.lower hs.chain.last)
    hs.chain.base hs.chain.full hs.chain.inside

theorem Witness.target (hw : Witness L E x w t B)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : ∀ i, (X i).val = x i) (hx : Function.Injective x)
    (hc : CurveField k (labelField k w)) (hg : gapGenus k (labelField k w) = 136) :
    crossField k t = labelField k w ∧
    labelField k w ≤ L.restrictScalars k ⊔ coordinates K (branchQuad B) ∧
    SevenOver (coordinates K (branchQuad B)) (labelField k w) := by
  have hd : CurveField k (crossField k t) :=
    ⟨top_fg (fg_adjoin_of_finite (Set.finite_range _)),hw.1.normal.one⟩
  have hs := hw.1.seven ρ X hp hX hx
  have he := rigid hc hg hd hw.2.1 hs
  exact ⟨he,he ▸ hw.1.chain.inside,he ▸ hs⟩

end Septic.Ninety
