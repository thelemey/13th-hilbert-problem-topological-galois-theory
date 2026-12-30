import Septic.ArnoldRadicals
import Septic.Composite
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! Записка 01, §§5–6. Тривиальность пересечения с совершенным расширением. -/
namespace Septic.Arnold
open IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem commutator_onto {G H : Type} [Group G] [Group H]
    (π : G →* H) (hπ : Function.Surjective π) :
    (commutator G).map π = commutator H := by
  rw [commutator,Subgroup.map_commutator,← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr hπ]
  rfl

theorem perfect_seven {G : Type} [Group G] (ρ : alternatingGroup (Fin 7) ≃* G) :
    commutator G = ⊤ := by
  rw [← commutator_onto ρ.toMonoidHom ρ.surjective,
    commutator_alternatingGroup_eq_top (by simp),← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.mpr ρ.surjective

variable [Normal K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]

theorem perfect_meet (hp : commutator (L ≃ₐ[K] L) = ⊤)
    (E : IntermediateField K Ω) (he : commutator (Ω ≃ₐ[K] Ω) ≤ fixingSubgroup E) :
    L ⊓ E = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  let y : L := ⟨x,hx.1⟩
  let π : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have ht : (commutator (Ω ≃ₐ[K] Ω)).map π = ⊤ :=
    (commutator_onto π (AlgEquiv.restrictNormalHom_surjective Ω)).trans hp
  have hf (τ : L ≃ₐ[K] L) : τ y = y := by
    obtain ⟨σ,hσ,rfl⟩ := (show τ ∈ (commutator (Ω ≃ₐ[K] Ω)).map π by rw [ht];trivial)
    apply L.val.injective
    exact (σ.restrictNormal_commutes L y).trans
      ((IntermediateField.mem_fixingSubgroup_iff E σ).mp (he hσ) x hx.2)
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  exact mem_bot.mpr ⟨a,congrArg Subtype.val ha⟩

theorem seven_radicals (ρ : alternatingGroup (Fin 7) ≃* (L ≃ₐ[K] L))
    {S : Set Ω} (h : ∀ u ∈ S, Radical K u) : L ⊓ adjoin K S = ⊥ :=
  perfect_meet L (perfect_seven ρ) _ (radicals_fixed h)

theorem preserve (ρ : alternatingGroup (Fin 7) ≃* (L ≃ₐ[K] L))
    {S : Set Ω} (hs : S.Finite) (h : ∀ u ∈ S, Radical K u) :
    let E := adjoin K S
    FiniteDimensional K E ∧ L ⊓ E = ⊥ ∧ IsGalois E (composite L E) ∧
      ∃ π : alternatingGroup (Fin 7) ≃* (composite L E ≃ₐ[E] composite L E),
        ∀ g a, π g (toComposite L E a) = toComposite L E (ρ g a) := by
  intro E
  letI : Finite S := hs
  have hi : L ⊓ E = ⊥ := seven_radicals L ρ h
  have hi' : E ⊓ L = ⊥ := (inf_comm E L).trans hi
  refine ⟨finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x),
    hi,isGalois_composite L E,?_⟩
  obtain ⟨e,he⟩ := base_change_equiv (toComposite L E) (composite_generated L E)
    (composite_intersection L E hi')
  refine ⟨ρ.trans e.symm,fun g a => ?_⟩
  change e.symm (ρ g) (toComposite L E a) = _
  rw [← he,e.apply_symm_apply]

end Septic.Arnold
