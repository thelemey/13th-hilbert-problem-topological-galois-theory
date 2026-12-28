import Septic.SignPatterns

/-! Записка 48, теорема 3. Подсчёт при заданном согласованном
выборе. Равенства описывают также все переходы из строки III. -/
namespace Septic
open Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v : Label → M}

def RankCounts (k : Type) [Field k] [Algebra k M] (v : Label → M) (a b c : ℕ) :=
  signCount k v 1 = a ∧ signCount k v 2 = b ∧ signCount k v 3 = c

def SignTable (k : Type) [Field k] [Algebra k M] (v : Label → M) :=
  RankCounts k v 0 0 64 ∨ RankCounts k v 0 1 63 ∨ RankCounts k v 1 7 56

theorem signCount_none {r : Cardinal}
    (h : ∀ S : Finset Label, S.card ≤ 3 → crossRank k (switchSigns S v) ≠ r) :
    signCount k v r = 0 := by
  apply card_eq_zero.mpr
  exact filter_eq_empty_iff.mpr (fun S hs => h S (signPatterns_mem.mp hs))

theorem signCount_center {r : Cardinal} (hr : crossRank k v = r)
    (h : ∀ S : Finset Label, S.card ≤ 3 → S.Nonempty → crossRank k (switchSigns S v) ≠ r) :
    signCount k v r = 1 := by
  apply card_eq_one.mpr
  refine ⟨∅,?_⟩
  ext S
  rw [mem_filter,signPatterns_mem,mem_singleton]
  refine ⟨fun hh => Classical.byContradiction fun hn => h S hh.1 (nonempty_iff_ne_empty.mpr hn) hh.2,?_⟩
  rintro rfl
  simp [switch_empty,hr]

variable [CharZero M]

theorem HighSquare.total (h : HighSquare k v) :
    signCount k v 1 + signCount k v 2 + signCount k v 3 = 64 := by
  unfold signCount
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ signPatterns, 1 := by
      apply sum_congr rfl
      intro S _
      rcases (h.cases S).1 with he|he|he <;> norm_num [he]
    _ = 64 := by simp [signPatterns_card]

theorem HighSquare.row_one (h : HighSquare k v)
    (ha : ∀ S : Finset Label, S.card ≤ 3 → crossRank k (switchSigns S v) = 3) :
    RankCounts k v 0 0 64 := by
  have h1 := signCount_none (v := v) (k := k) (r := 1) (fun S hs => by rw [ha S hs];norm_num)
  have h2 := signCount_none (v := v) (k := k) (r := 2) (fun S hs => by rw [ha S hs];norm_num)
  exact ⟨h1,h2,by simpa [h1,h2] using h.total⟩

theorem HighSquare.row_two (h : HighSquare k v) (hr : crossRank k v = 2)
    (ha : ∀ S : Finset Label, S.card ≤ 3 → S.Nonempty → crossRank k (switchSigns S v) = 3) :
    RankCounts k v 0 1 63 := by
  have h1 : signCount k v 1 = 0 := by
    apply signCount_none
    intro S hs
    rcases eq_empty_or_nonempty S with rfl|hp
    · rw [switch_empty,hr];norm_num
    · rw [ha S hs hp];norm_num
  have h2 := signCount_center hr (fun S hs hp => by rw [ha S hs hp];norm_num)
  have ht := h.total
  exact ⟨h1,h2,by omega⟩

theorem HighSquare.row_three (h : HighSquare k v) (hs : NoShortVector (logSpan k v))
    (ho : crossRank k v = 1) : RankCounts k v 1 7 56 := by
  have h1 := signCount_center ho (fun S hc hp => by
    rw [h.from_one hs ho hc,if_neg (card_pos.mpr hp).ne']
    split <;> norm_num)
  have h2 : signCount k v 2 = 7 := by
    have he : signPatterns.filter (fun S => crossRank k (switchSigns S v) = 2) =
        (univ : Finset Label).powersetCard 1 := by
      ext S
      rw [mem_filter,signPatterns_mem,mem_powersetCard,and_iff_right (subset_univ S)]
      by_cases hc : S.card ≤ 3
      · rw [and_iff_right hc,h.from_one hs ho hc]
        split_ifs <;> norm_num <;> omega
      · exact iff_of_false (fun hh => hc hh.1) (by omega)
    rw [signCount,he,card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_one_right]
  have ht := h.total
  exact ⟨h1,h2,by omega⟩

theorem SignTable.transfer {u : Label → M} (h : SignTable k u)
    (hn : ∀ i, v i ≠ 0) (he : ∀ i, v i^2 = u i^2) : SignTable k v := by
  simpa only [SignTable,RankCounts,signCount_transfer k hn he] using h

end Septic
