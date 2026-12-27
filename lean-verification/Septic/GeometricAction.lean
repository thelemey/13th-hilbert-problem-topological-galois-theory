import Septic.GeometricFiber
import Septic.AmbientAutomorphism

/-! Записка 45. Полулинейный перенос. При каждой перестановке
выбираем продолжение автоморфизма и ограничиваем его на композит.
Согласованного выбора всех продолжений не требуется. -/
namespace Septic
open IntermediateField
variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]
    {y : Label → M} {G : IntermediateField k Ω}
    [IsAlgClosed Ω]

theorem ambient_extension (j : M →ₐ[k] Ω) (e : M ≃ₐ[k] M) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ a, σ (j a) = j (e a) := by
  letI : Algebra M Ω := j.toAlgebra
  obtain ⟨σ,hσ⟩ := extend_ambient (M := Ω) e.toRingEquiv
  have he (a) : σ (j a) = j (e a) := hσ a
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) ?_,he⟩
  intro b
  rw [← j.commutes,he,e.commutes]

theorem ambient_realizes (j : M →ₐ[k] Ω) (r : Realizes k y) :
    Realizes k (j ∘ y) := by
  intro g
  obtain ⟨e,he⟩ := r g
  obtain ⟨σ,hσ⟩ := ambient_extension j e
  exact ⟨σ,fun i => (hσ (y i)).trans (congrArg j (he i))⟩

omit [IsAlgClosed Ω] in
theorem stable_constants {z : Label → Ω} (r : Realizes k z) (hi : Function.Injective z)
    {g : A7} {σ : Ω ≃ₐ[k] Ω} (he : ∀ i, σ (z i) = z (g • i)) :
    (fiberBase k z).map σ.toAlgHom = fiberBase k z := by
  have hi' (i) : σ.symm (z i) = z (g⁻¹ • i) := by
    apply σ.injective
    rw [σ.apply_symm_apply,he,smul_inv_smul]
  apply le_antisymm (map_le_iff_le_comap.mpr (preserved_fiber_base hi he r))
  intro a ha
  exact ⟨σ.symm a,preserved_fiber_base hi hi' r a ha,σ.apply_symm_apply a⟩

theorem geometric_realizes (j : M →ₐ[k] Ω) (r : Realizes k y) (hi : Function.Injective y) :
    Realizes k (fiberEmbedding j y ∘ y) := by
  intro g
  obtain ⟨e,he⟩ := r g
  obtain ⟨σ,hσ⟩ := ambient_extension j e
  have hz (i) : σ ((j ∘ y) i) = (j ∘ y) (g • i) :=
    (hσ (y i)).trans (congrArg j (he i))
  have hs : j.fieldRange.map σ.toAlgHom = j.fieldRange := by
    ext a
    constructor
    · rintro ⟨b,⟨c,rfl⟩,rfl⟩
      exact ⟨e c,(hσ c).symm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨j (e.symm c),⟨_,rfl⟩,(hσ _).trans (congrArg j (e.apply_symm_apply c))⟩
  let G := geometricFiber j y
  have hh : G.map σ.toAlgHom = G := by
    unfold G geometricFiber
    rw [IntermediateField.map_sup,hs,stable_constants (ambient_realizes j r) (j.injective.comp hi) hz]
  exact ⟨(G.equivMap σ.toAlgHom).trans (equivOfEq hh),fun i => Subtype.ext (hz i)⟩

end Septic
