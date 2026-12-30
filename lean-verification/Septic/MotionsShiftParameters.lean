import Septic.MotionsIndependentSpecialization

/-! Записка 61. §6. Достаточно одного значения параметров над полем определения. -/
namespace Septic.Motions
open MvPolynomial Finset IntermediateField
open scoped Classical
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] {t : I → M}

theorem shifted_field (c : I → F) (t : I → M) :
    adjoin F (Set.range (fun i => t i - algebraMap F M (c i))) = adjoin F (Set.range t) := by
  let L := adjoin F (Set.range t)
  let N := adjoin F (Set.range (fun i => t i - algebraMap F M (c i)))
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact L.sub_mem (subset_adjoin F _ (Set.mem_range_self i)) (L.algebraMap_mem _)
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have he : t i - algebraMap F M (c i) ∈ N := subset_adjoin F _ (Set.mem_range_self i)
  have hu := N.add_mem he (N.algebraMap_mem (c i))
  rwa [sub_add_cancel] at hu

theorem independent_at [Fintype I] (Y : J → MvPolynomial I E) (c : I → F)
    (hy : AlgebraicIndependent F (fun j => aeval (algebraMap F E ∘ c) (Y j)))
    (ht : AlgebraicIndependent E t) :
    AlgebraicIndependent (adjoin F (Set.range t)) (fun j => aeval t (Y j)) := by
  let u := fun i => t i - algebraMap F M (c i)
  let a := algebraMap F E ∘ c
  let Z := fun j => aeval (fun i => X i + C (a i) : I → MvPolynomial I E) (Y j)
  have he : adjoin E (Set.range u) = adjoin E (Set.range t) := by
    convert shifted_field a t using 2
    simp [u,a,Function.comp_def,← IsScalarTower.algebraMap_apply]
  have hu : AlgebraicIndependent E u := HasseWitt.independent_generators ht fun i => by
    rw [he];exact subset_adjoin _ _ (Set.mem_range_self i)
  have hz : (fun j => aeval (0 : I → E) (Z j)) = fun j => aeval a (Y j) := by
    funext j
    unfold Z
    rw [comp_aeval_apply]
    simp
  have hz' : (fun j => aeval u (Z j)) = fun j => aeval t (Y j) := by
    funext j
    unfold Z
    rw [comp_aeval_apply]
    simp [u,a,← IsScalarTower.algebraMap_apply]
  have hv := independent_specialization (F:=F) Z (by rw [hz]; exact hy) hu
  rw [hz',show adjoin F (Set.range u) = _ from shifted_field c t] at hv
  exact hv

end Septic.Motions
