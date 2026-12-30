import Septic.PlacesPatchOpen
import Septic.PlacesTests
import Septic.PlacesApproximation

/-! Записка 59. §4. Равномерное конечное множество приближений каждого из тестовых элементов. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
open HasseWitt
variable {E : IntermediateField K Ω} {T : Set (ValuationSubring K)} {s : Set Ω}

theorem uniform_one [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] (hc : IsCompact T)
    (ht : ∀ W ∈ T, Low k W) {z : Ω} (hz : z ≠ 0) :
    ∃ B : Set Ω, B.Finite ∧ B ⊆ generation k K Ω ∧
      ∀ V : ValuationSubring Ω, restrictPlace K V ∈ T → ∃ y ∈ B, Reduces V (z / y) 1 := by
  let F := generation k K Ω
  let Y : Set (ValuationSubring Ω) := restrictPlace K ⁻¹' T
  have hy : IsCompact Y := hc.preimage_continuous restrict_continuous
  let U (y : F) := {V : ValuationSubring Ω | Reduces V (z / y.val) 1}
  have hu : Y ⊆ ⋃ y : F, U y := by
    intro V hv
    obtain ⟨y,hf,hr⟩ := approximate V (ht _ hv) hz
    exact Set.mem_iUnion.mpr ⟨⟨y,hf⟩,hr⟩
  obtain ⟨t,hh⟩ := hy.elim_finite_subcover U (fun y => (one_clopen _).isOpen) hu
  refine ⟨Subtype.val '' (t : Set F),t.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  intro V hv
  obtain ⟨y,hy',hr⟩ := Set.mem_iUnion₂.mp (hh hv)
  exact ⟨y.val,⟨y,hy',rfl⟩,hr⟩

theorem uniform_finite [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] (hc : IsCompact T)
    (ht : ∀ W ∈ T, Low k W) (hs : s.Finite) (hz : 0 ∉ s) :
    ∃ B : Set Ω, B.Finite ∧ B ⊆ generation k K Ω ∧
      ∀ V : ValuationSubring Ω, restrictPlace K V ∈ T → ∀ z ∈ s, ∃ y ∈ B, Reduces V (z / y) 1 := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.finite_empty,Set.empty_subset _,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨B,hb,hl,hr⟩ := ih (fun h => hz (Set.mem_insert_of_mem _ h))
    obtain ⟨C,hc',hl',hr'⟩ := uniform_one hc ht
      (show a ≠ 0 from fun e => hz (Set.mem_insert_iff.mpr (Or.inl e.symm)))
    refine ⟨B ∪ C,hb.union hc',Set.union_subset hl hl',?_⟩
    intro V hv z h
    rcases Set.mem_insert_iff.mp h with rfl|hs
    · obtain ⟨y,hy,he⟩ := hr' V hv
      exact ⟨y,Or.inr hy,he⟩
    obtain ⟨y,hy,he⟩ := hr V hv z hs
    exact ⟨y,Or.inl hy,he⟩

end Septic.Places
