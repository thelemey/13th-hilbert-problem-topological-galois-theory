import Septic.PlacesFamily
import Septic.TwoParameters

/-! Записка 59. §1. Конечный набор элементов первого поколения лежит в башне с исходными аргументами. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
variable {E : IntermediateField K Ω} {s : Set Ω}

def Original (k : Type) [Field k] [Algebra k K] (E : IntermediateField K Ω) : Prop :=
  ∃ t : Set Ω, t.Finite ∧ t ⊆ ⋃ D : Argument k K, elements Ω D ∧ E = adjoin K t

theorem Original.inside (h : Original k E) : E ≤ generation k K Ω := by
  obtain ⟨t,_,ht,rfl⟩ := h
  rw [generation_eq]
  exact adjoin.mono _ _ _ ht

theorem finite_inside (hs : s.Finite) (hh : s ⊆ generation k K Ω) :
    ∃ E : IntermediateField K Ω, Original k E ∧ s ⊆ E := by
  let U := ⋃ D : Argument k K, elements Ω D
  rw [generation_eq] at hh
  have he (z : s) : ∃ t : Finset Ω, (t : Set Ω) ⊆ U ∧ z.val ∈ adjoin K (t : Set Ω) :=
    exists_finset_of_mem_adjoin (hh z.property)
  choose t ht hz using he
  letI : Finite s := hs
  let B := ⋃ z : s, (t z : Set Ω)
  have hb : B.Finite := Set.finite_iUnion (fun z => (t z).finite_toSet)
  refine ⟨adjoin K B,⟨B,hb,Set.iUnion_subset ht,rfl⟩,?_⟩
  intro z h
  exact adjoin.mono K _ _ (Set.subset_iUnion (fun a : s => (t a : Set Ω)) ⟨z,h⟩) (hz ⟨z,h⟩)

theorem Original.finite (h : Original k E) : FiniteDimensional K E := by
  obtain ⟨t,ht,hu,rfl⟩ := h
  have hi (z) (hz : z ∈ t) : IsIntegral K z := by
    obtain ⟨D,hD⟩ := Set.mem_iUnion.mp (hu hz)
    exact ((show IsAlgebraic D.val z from hD).tower_top K).isIntegral
  letI : Finite t := ht
  exact IntermediateField.finiteDimensional_adjoin hi

end Septic.Places
