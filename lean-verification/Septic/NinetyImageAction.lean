import Septic.NinetyAmbient

/-! Записка 52. Перенос согласованного действия с семи меток общего сечения в надполе. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω N : Type} [Field k] [Field Ω] [Field N] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [Algebra K N] [Algebra L N] [IsScalarTower K L N]

theorem image_action [IsAlgClosed Ω] {R : IntermediateField K N} (j : N →ₐ[L] Ω)
    (α : A7 ≃* (L ≃ₐ[K] L)) (π : A7 ≃* (N ≃ₐ[R] N))
    {X : Label → L} {x : Label → Ω} {z : Label → N}
    (hX : ∀ i, (X i).val = x i) (hp : PermutesSeven α X)
    (he : ∀ g a, π g (algebraMap L N a) = algebraMap L N (α g a))
    (hw : ∀ g i, π g (z i) = z (g • i)) :
    PairedAction (imageBase R j) x (j ∘ z) := by
  intro g
  letI : Algebra N Ω := j.toAlgebra
  obtain ⟨σ,hσ⟩ := extend_ambient (M:=Ω) (π g).toRingEquiv
  have hh (a) : σ (j a) = j (π g a) := hσ a
  have hc (a : imageBase R j) : σ (algebraMap (imageBase R j) Ω a) =
      algebraMap (imageBase R j) Ω a := by
    obtain ⟨b,hb,hba⟩ := a.property
    change j b = a.val at hba
    change σ a.val = a.val
    rw [← hba,hh]
    exact congrArg j ((π g).commutes (⟨b,hb⟩ : R))
  refine ⟨AlgEquiv.ofRingEquiv hc,?_,?_⟩
  · intro i
    have hu : j (algebraMap L N (X i)) = x i := (j.commutes _).trans (hX i)
    change σ (x i) = _
    rw [← hu,hh,he,hp,j.commutes]
    exact hX _
  · intro i
    exact (hh (z i)).trans (congrArg j (hw g i))

end Septic.Ninety
