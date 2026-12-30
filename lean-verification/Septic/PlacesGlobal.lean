import Septic.PlacesExclusion
import Septic.Composite

/-! Записка 59. §2. Глобальная часть теоремы 1 и все промежуточные поля одновременно. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] {L : IntermediateField K Ω} [IsGalois K L]
    {ρ : A7 ≃* (L ≃ₐ[K] L)}

variable [CharZero K] [IsGalois K Ω]

theorem intersection (hn : ¬ HasCompression k ρ) :
    generation k K Ω ⊓ L = ⊥ := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  apply eq_bot_iff.mpr
  rintro z ⟨hz,hl⟩
  obtain ⟨s,hs⟩ := exists_finset_of_mem_iSup (show z ∈ ⨆ D : Argument k K, piece Ω D from hz)
  let N := pile Ω s
  letI : IsGalois K N := ⟨⟩
  have hh : (⟨z,hl⟩ : L) ∈ (⊥ : IntermediateField K L) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro g
    obtain ⟨σ,hσ,rfl⟩ := normal_all ρ (exclusion hn s) g
    apply (algebraMap L Ω).injective
    rw [σ.restrictNormal_commutes]
    exact hσ z hs
  obtain ⟨a,ha⟩ := mem_bot.mp hh
  exact mem_bot.mpr ⟨a,congrArg Subtype.val ha⟩

theorem global_group (hn : ¬ HasCompression k ρ) {E : IntermediateField K Ω}
    (he : E ≤ generation k K Ω) :
    E ⊓ L = ⊥ ∧ IsGalois E (composite L E) ∧
    ∃ π : A7 ≃* (composite L E ≃ₐ[E] composite L E),
      ∀ g a, π g (toComposite L E a) = toComposite L E (ρ g a) := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  have hi : E ⊓ L = ⊥ := eq_bot_iff.mpr
    ((inf_le_inf_right L he).trans (intersection hn).le)
  obtain ⟨e,hh⟩ := base_change_equiv (toComposite L E) (composite_generated L E)
    (composite_intersection L E hi)
  refine ⟨hi,isGalois_composite L E,ρ.trans e.symm,fun g a => ?_⟩
  change e.symm (ρ g) (toComposite L E a) = _
  rw [← hh,e.apply_symm_apply]

end Septic.Places
