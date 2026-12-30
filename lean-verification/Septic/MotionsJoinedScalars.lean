import Septic.MotionsIndependentRows

/-! Записка 61. §6. Два последовательных присоединения над разными полями в одной башне. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F B M : Type} [Field F] [Field B] [Field M] [Algebra F B] [Algebra B M]
    [Algebra F M] [IsScalarTower F B M]

theorem joined_scalars (S : Set B) (T : Set M) :
    let D := adjoin F S
    (adjoin D T).restrictScalars F = adjoin F (algebraMap B M '' S ∪ T) := by
  intro D
  let f := IsScalarTower.toAlgHom F B M
  let L := adjoin F (algebraMap B M '' S ∪ T)
  have he : D.map f ≤ L := by
    rw [show D = adjoin F S from rfl,adjoin_map]
    exact adjoin.mono F _ _ Set.subset_union_left
  apply le_antisymm
  · intro x hx
    change x ∈ adjoin D T at hx
    refine adjoin_induction D (p:=fun y _ => y ∈ L) ?_ ?_ ?_ ?_ ?_ hx
    · exact fun _ ha => subset_adjoin F _ (Or.inr ha)
    · exact fun a => he ⟨a.val,a.property,rfl⟩
    · exact fun _ _ _ _ => L.add_mem
    · exact fun _ _ => L.inv_mem
    · exact fun _ _ _ _ => L.mul_mem
  apply adjoin_le_iff.mpr
  rintro _ (⟨a,ha,rfl⟩|hx)
  · exact (adjoin D T).algebraMap_mem (⟨a,subset_adjoin F _ ha⟩ : D)
  exact subset_adjoin D T hx

end Septic.Motions
