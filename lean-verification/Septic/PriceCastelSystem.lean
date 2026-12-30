import Septic.PriceCastelCoordinates

/-! Записка 58. §8. Кастельнуово для произвольной конечномерной серии, содержащей единицу. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k U : Type} [Field k] [Field U] [Algebra k U]
    {W : Submodule k U} {r : ℕ}

theorem series_generators [FiniteDimensional k W] :
    ∃ f : Fin (finrank k W) → U, Submodule.span k (Set.range f) = W ∧
      adjoin k (Set.range f) = adjoin k (W : Set U) := by
  let b := Module.finBasis k W
  let f := W.subtype ∘ b
  have he : Submodule.span k (Set.range f) = W := by
    rw [show f = W.subtype ∘ b from rfl,Set.range_comp,← Submodule.map_span,
      b.span_eq,Submodule.map_top,Submodule.range_subtype]
  refine ⟨f,he,le_antisymm (adjoin.mono _ _ _ (by rintro _ ⟨i,rfl⟩;exact (b i).property)) ?_⟩
  apply adjoin_le_iff.mpr
  let A := adjoin k (Set.range f)
  have hl : W ≤ A.toSubalgebra.toSubmodule := by
    rw [← he]
    exact Submodule.span_le.mpr (subset_adjoin k _)
  exact fun _ hx => hl hx

theorem castel_system [IsAlgClosed k] [CharZero U] [FiniteDimensional k W]
    (hc : CurveField k U) (hg : adjoin k (W : Set U) = ⊤) (ho : (1:U) ∈ W)
    (hr : 2 ≤ r) (hw : r+1 ≤ finrank k W) :
    ∃ z ∈ W, Transcendental k z ∧
      (∀ a ∈ W, ∀ w : Point k U, w.val a ≤ max 1 (w.val z)) ∧
      2 * gapGenus k U ≤ castelFormula (finrank k⟮z⟯ U) r := by
  obtain ⟨f,hf,he⟩ := series_generators (W:=W)
  rw [hg] at he
  obtain ⟨q,hq⟩ : ∃ q, Transcendental k (f q) := by
    by_contra h
    have hl : adjoin k (Set.range f) ≤ algebraicClosure k U := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact mem_algebraicClosure_iff.mpr (not_not.mp (not_exists.mp h i))
    rw [he] at hl
    letI : Algebra.IsAlgebraic k U := ⟨fun z => mem_algebraicClosure_iff.mp (hl (show z ∈ (⊤ : IntermediateField k U) from trivial))⟩
    exact zero_ne_one ((trdeg_eq_zero (R:=k) (A:=U)).symm.trans hc.trdeg)
  have hs : cutSpan k f = W := by
    rw [cutSpan,Submodule.span_insert,hf]
    exact sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ho))
  rw [← hs] at hw ⊢
  exact castel_coordinates hc he hq hr hw

end Septic.Price
