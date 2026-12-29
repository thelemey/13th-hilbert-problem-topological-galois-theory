import Septic.FourList

/-! Записка 51. Три разбиения четвёрки на две неупорядоченные пары. -/
namespace Septic.Parameters
open Finset
open scoped Classical
variable {α β : Type} [DecidableEq α] {S A B V U : Finset α}

noncomputable def withPartner (S : Finset α) (a b : α) : Finset (Finset α) :=
  {{a,b},S \ {a,b}}

noncomputable def splits (S : Finset α) : Finset (Finset (Finset α)) :=
  if h : S.Nonempty then
    (S.erase h.choose).image (withPartner S h.choose)
  else ∅

theorem splits_le (hc : S.card ≤ 4) : (splits S).card ≤ 3 := by
  unfold splits
  split_ifs with h
  · refine card_image_le.trans ?_
    rw [card_erase_of_mem h.choose_spec]
    omega
  simp

theorem split_left (ha : A.card = 2) (hd : Disjoint A B) (a : α) (h : a ∈ A) :
    {A,B} ∈ ((A ∪ B).erase a).image (withPartner (A ∪ B) a) := by
  have he : (A.erase a).card = 1 := by rw [card_erase_of_mem h,ha]
  obtain ⟨b,hb⟩ := card_eq_one.mp he
  have hh := mem_erase.mp (hb.symm ▸ mem_singleton_self b : b ∈ A.erase a)
  have ht : ({a,b} : Finset α) = A := by rw [← hb,insert_erase h]
  refine mem_image.mpr ⟨b,mem_erase.mpr ⟨hh.1,mem_union_left _ hh.2⟩,?_⟩
  rw [withPartner,ht,union_sdiff_cancel_left hd]

theorem in_splits (ha : A.card = 2) (hb : B.card = 2) (hd : Disjoint A B) :
    {A,B} ∈ splits (A ∪ B) := by
  have h : (A ∪ B).Nonempty := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨a,mem_union_left _ ha⟩
  rw [splits,dif_pos h]
  rcases mem_union.mp h.choose_spec with he|he
  · exact split_left ha hd _ he
  have ht := split_left hb hd.symm _ he
  rw [pair_comm,union_comm] at ht
  exact ht

noncomputable def partitionList (V U A : Finset α) :=
  (fourList V U A).biUnion splits

theorem list_bound (V U : Finset α) (ha : A.card = 2) :
    (partitionList V U A).card ≤ 3 * (V.card.choose 4 + (U \ A).card.choose 2) := by
  rw [mul_comm]
  refine (batched_bound (fourList V U A) splits 3 ?_).trans (Nat.mul_le_mul_right _ (four_list_bound V U A))
  intro S hs
  apply splits_le
  rcases mem_union.mp hs with hh|hh
  · exact (mem_powersetCard.mp hh).2.le
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hh
  exact (card_union_le _ _).trans (by rw [ha,(mem_powersetCard.mp ht).2])

end Septic.Parameters
