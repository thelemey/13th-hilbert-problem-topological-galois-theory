import Septic.SignOrbits
import Septic.SignBalance

/-! Записка 45, §6. Сравнение стоимости точки с числом
реализуемых ею ориентированных разбиений каждого типа. -/
namespace Septic
open Finset SignProfile
variable {d : SignProfile} {m ε W : ℤ}

theorem SignProfile.LocalWeight.ordinary_cost (h : d.LocalWeight m ε W) :
    120 * (d.ordinaryTags.card : ℤ) ≤ cost m ε W := by
  unfold ordinaryTags
  split
  · next he => simpa using h.bounds.2.2.1 he
  · simpa using h.bounds.1

theorem SignProfile.LocalWeight.two_cost (h : d.LocalWeight m ε W) :
    40 * ((d.markedTags 2).card : ℤ) ≤ cost m ε W := by
  cases he : d.mark with
  | none => simpa [markedTags,he] using h.bounds.1
  | some i =>
    by_cases hc : d.A.card = 2
    · have hh := h.bounds.2.2.2.1 ⟨by simp [he],hc⟩
      simpa [markedTags,he,hc] using hh
    · simpa [markedTags,he,hc] using h.bounds.1

theorem SignProfile.LocalWeight.three_cost (h : d.LocalWeight m ε W) :
    45 * ((d.markedTags 3).card : ℤ) ≤ 2 * cost m ε W := by
  have hn := h.bounds.1
  cases he : d.mark with
  | none => simp [markedTags,he,hn]
  | some i =>
    by_cases hc : d.A.card = 3
    · have hh := h.bounds.2.2.2.2.1 ⟨by simp [he],hc⟩
      have hl : (d.markedTags 3).card ≤ 2 := by
        simp only [markedTags,he,hc,if_true]
        exact (card_insert_le _ _).trans (by simp)
      omega
    · simp [markedTags,he,hc,hn]

theorem total_tag_cost {ι κ : Type} [DecidableEq κ] {Z : Finset ι}
    {tags : ι → Finset κ} {c : ι → ℤ} {n : ℕ} {a b : ℤ}
    (ha : 0 ≤ a) (hn : n ≤ (Z.biUnion tags).card)
    (hc : ∀ i ∈ Z, a * ((tags i).card : ℤ) ≤ b * c i) :
    a * n ≤ b * ∑ i ∈ Z, c i := by
  have he := hn.trans card_biUnion_le
  have hl := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr he) ha
  have hh := sum_le_sum hc
  rw [← mul_sum,← mul_sum] at hh
  refine le_trans ?_ hh
  rw [← Nat.cast_sum]
  exact hl

end Septic
