import Septic.RegularEstimates

/-! Записка 51. Конкретная модель композита поля разложения и расширения констант. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField
variable {K F M Ω : Type} [Field K] [Field F] [Field M] [Field Ω]
    [Algebra K F] [Algebra K M] [Algebra K Ω] [Algebra M Ω] [IsScalarTower K M Ω]

noncomputable abbrev joined (M : Type) [Field M] [Algebra M Ω] (j : F →ₐ[K] Ω) :=
  adjoin M (Set.range j)

noncomputable def joinedMap (M : Type) [Field M] [Algebra M Ω] (j : F →ₐ[K] Ω) :
    F →+* joined M j :=
  j.toRingHom.codRestrict (joined M j).toSubring fun z => subset_adjoin M _ (Set.mem_range_self z)

noncomputable def joinedAlgebra (M : Type) [Field M] [Algebra M Ω] (j : F →ₐ[K] Ω) :
    Algebra F (joined M j) := (joinedMap M j).toAlgebra

theorem joined_tower (j : F →ₐ[K] Ω) :
    letI := joinedAlgebra M j
    IsScalarTower K F (joined M j) := by
  letI := joinedAlgebra M j
  apply IsScalarTower.of_algebraMap_eq
  intro a
  apply Subtype.ext
  exact (j.commutes a).symm

omit [Algebra K M] [IsScalarTower K M Ω] in
theorem joined_generate (M : Type) [Field M] [Algebra M Ω] (j : F →ₐ[K] Ω) :
    letI := joinedAlgebra M j
    adjoin M (Set.range (algebraMap F (joined M j))) = ⊤ := by
  letI := joinedAlgebra M j
  let D := joined M j
  have he : D.val '' Set.range (algebraMap F D) = Set.range j := by
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    rintro ⟨a,rfl⟩
    exact ⟨_,Set.mem_range_self a,rfl⟩
  apply lift_injective D
  rw [lift_adjoin,lift_top]
  change adjoin M (D.val '' Set.range (algebraMap F D)) = D
  rw [he]

end Septic.Parameters
