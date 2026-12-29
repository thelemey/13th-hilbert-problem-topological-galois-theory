import Septic.InvariantFields
import Septic.SevenRelations
import Septic.TripleGroup

/-! Записка 54. §4. Поле упорядоченной пары имеет степень 42. Вычисление через индекс поточечного стабилизатора. -/
namespace Septic.Frobenius
open Finset IntermediateField Module Equiv MulAction
open scoped Classical IntermediateField
variable {K Y : Type} [Field K] [Field Y] [Algebra K Y] {z : Label → Y}
    {π : A7 ≃* (Y ≃ₐ[K] Y)} (hi : Function.Injective z)
    (he : ∀ g i, π g (z i) = z (g • i))

abbrev Ordered := Fin 2 ↪ Label

theorem ordered_index (p : Ordered) : (stabilizer A7 p).index = 42 := by
  letI : IsMultiplyPretransitive A7 Label 2 := by
    letI := AlternatingGroup.isMultiplyPretransitive Label
    exact isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  rw [index_stabilizer,orbit_eq_univ,Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  decide

include he hi

theorem ordered_fix (p : Ordered) :
    (adjoin K (Set.range (z ∘ p))).fixingSubgroup =
      (stabilizer A7 p).map π.toMonoidHom := by
  ext σ
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := π.surjective σ
    refine ⟨g,mem_stabilizer_iff.mpr ?_,rfl⟩
    apply DFunLike.ext
    intro i
    apply hi
    have hh := (mem_fixingSubgroup_iff _ _).mp h _ (subset_adjoin K _ (Set.mem_range_self i))
    exact (he g (p i)).symm.trans hh
  · rintro ⟨g,hg,rfl⟩
    let Y₀ := adjoin K (Set.range (z ∘ p))
    have hh : (π g).toAlgHom.comp Y₀.val = Y₀.val := by
      apply adjoin_algHom_ext K
      rintro _ ⟨i,rfl⟩
      have ht : g • p i = p i := DFunLike.congr_fun (mem_stabilizer_iff.mp hg) i
      exact (he _ _).trans (congrArg z ht)
    exact (mem_fixingSubgroup_iff _ _).mpr fun x hx =>
      DFunLike.congr_fun hh (⟨x,hx⟩ : Y₀)

theorem ordered_degree [IsGalois K Y] (p : Ordered) :
    finrank K (adjoin K (Set.range (z ∘ p))) = 42 := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K Y
  rw [← IsGalois.fixedField_fixingSubgroup (adjoin K (Set.range (z ∘ p))),
    degree_fixed_field,ordered_fix hi he]
  exact ((stabilizer A7 p).index_map_equiv π).trans (ordered_index p)

theorem pair_degree [IsGalois K Y] {i j : Label} (hij : i ≠ j) :
    finrank K (adjoin K ({z i,z j} : Set Y)) = 42 := by
  let p : Ordered := ⟨![i,j],by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have hh : Set.range (z ∘ p) = ({z i,z j} : Set Y) := by
    ext x
    simp only [Set.mem_range,Function.comp_apply,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨a,rfl⟩
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [← hh]
  exact ordered_degree hi he p

end Septic.Frobenius
