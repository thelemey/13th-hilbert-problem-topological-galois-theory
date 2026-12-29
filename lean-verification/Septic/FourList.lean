import Septic.OddFibers

/-! Записка 51. Перебор допустимых четвёрок с выделенной парой или без неё. -/
namespace Septic.Parameters
open Finset
open scoped Classical
variable {α β : Type} [DecidableEq α] {S A B V U : Finset α}

noncomputable def fourList (V U A : Finset α) : Finset (Finset α) :=
  V.powersetCard 4 ∪ ((U \ A).powersetCard 2).image (fun T => A ∪ T)

theorem four_list_bound (V U A : Finset α) :
    (fourList V U A).card ≤ V.card.choose 4 + (U \ A).card.choose 2 := by
  refine (card_union_le _ _).trans ?_
  apply Nat.add_le_add
  · rw [card_powersetCard]
  · refine card_image_le.trans ?_
    rw [card_powersetCard]

theorem in_four_list (hc : S.card = 4) (ha : A.card = 2)
    (hu : S ⊆ U) (hv : ¬ A ⊆ S → S ⊆ V) : S ∈ fourList V U A := by
  by_cases hh : A ⊆ S
  · apply mem_union_right
    apply mem_image.mpr
    refine ⟨S \ A, mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hh⟩
    · intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨hu hz,hn⟩
    rw [card_sdiff_of_subset hh,hc,ha]
  exact mem_union_left _ (mem_powersetCard.mpr ⟨hv hh,hc⟩)

omit [DecidableEq α] in
theorem batched_bound [DecidableEq β] (T : Finset α) (f : α → Finset β) (n : ℕ)
    (h : ∀ i ∈ T, (f i).card ≤ n) : (T.biUnion f).card ≤ T.card*n := by
  refine card_biUnion_le.trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

end Septic.Parameters
