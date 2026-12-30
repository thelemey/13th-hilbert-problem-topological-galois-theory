import Septic.FiniteGeneration

/-! Записка 59. §5. Конечная порождённость после конечного расширения. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower k K Ω]

open Module

theorem finite_generation [FiniteDimensional K Ω] (hk : (⊤ : IntermediateField k K).FG) :
    (⊤ : IntermediateField k Ω).FG := by
  obtain ⟨s,hs,he⟩ := fg_def.mp hk
  let f := IsScalarTower.toAlgHom k K Ω
  let b := finBasis K Ω
  let T := f '' s ∪ Set.range b
  let B := adjoin k T
  have hh (c : K) : algebraMap K Ω c ∈ B := by
    have hc : c ∈ adjoin k s := by rw [he];trivial
    have hp : algebraMap K Ω c ∈ (adjoin k s).map f := ⟨c,hc,rfl⟩
    rw [adjoin_map] at hp
    exact adjoin.mono k _ _ Set.subset_union_left hp
  refine fg_def.mpr ⟨T,(hs.image f).union (Set.finite_range _),eq_top_iff.mpr ?_⟩
  intro x _
  rw [← b.sum_repr x]
  refine B.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact B.mul_mem (hh _) (subset_adjoin k _ (Or.inr (Set.mem_range_self i)))

end Septic.Places
