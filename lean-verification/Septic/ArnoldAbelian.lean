import Septic.ArnoldPerfect
import Mathlib.FieldTheory.Normal.Closure

/-! Записка 01, §6. Нормальность поля, порождённого радикалами,
и коммутативность его группы Галуа. -/
namespace Septic.Arnold
open IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {S : Set Ω}

theorem radicals_normal (h : ∀ u ∈ S, Radical K u) : Normal K (adjoin K S) := by
  apply normal_iff_forall_map_le'.mpr
  intro σ
  rw [adjoin_map,adjoin_le_iff]
  rintro _ ⟨u,hu,rfl⟩
  change σ u ∈ adjoin K S
  obtain ⟨a,ha⟩ := (h u hu).multiple σ
  rw [ha]
  exact mul_mem ((adjoin K S).algebraMap_mem _) (subset_adjoin K _ hu)

theorem radicals_abelian (h : ∀ u ∈ S, Radical K u) :
    ∀ σ τ : adjoin K S ≃ₐ[K] adjoin K S, σ * τ = τ * σ := by
  let E := adjoin K S
  letI : Normal K E := radicals_normal h
  let π : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hp : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective Ω
  intro σ τ
  obtain ⟨s,rfl⟩ := hp σ
  obtain ⟨t,rfl⟩ := hp τ
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← map_commutatorElement]
  have hs : ⁅s,t⁆ ∈ commutator (Ω ≃ₐ[K] Ω) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have he := (IntermediateField.mem_fixingSubgroup_iff E _).mp (radicals_fixed h hs)
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  exact ((⁅s,t⁆ : Ω ≃ₐ[K] Ω).restrictNormal_commutes E x).trans (he x x.property)

theorem finite_abelian [CharZero K] (hs : S.Finite) (h : ∀ u ∈ S, Radical K u) :
    FiniteDimensional K (adjoin K S) ∧ IsGalois K (adjoin K S) ∧
      ∀ σ τ : adjoin K S ≃ₐ[K] adjoin K S, σ * τ = τ * σ := by
  letI : Finite S := hs
  letI : FiniteDimensional K (adjoin K S) :=
    finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  letI := radicals_normal h
  exact ⟨inferInstance,⟨⟩,radicals_abelian h⟩

end Septic.Arnold
