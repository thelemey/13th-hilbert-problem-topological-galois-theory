import Septic.PriceSevenSylow
import Septic.PriceFiftySix

/-! Записка 58. §6. Полный список допустимых порядков и чисел силовских семёрок. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

private theorem order_candidates :
    ∀ m : Fin 169, 7 ∣ m.val → m.val ∣ 168 → m.val % 49 ∣ 42 → m.val ≠ 56 →
      m.val ∈ [7,14,21,42,168] := by decide +kernel

theorem seven_orders (ht : IsPretransitive H Label) (hn : ¬ A7 ≤ H) :
    Nat.card H ∈ [7,14,21,42,168] := by
  have hd := transitive_order ht hn
  have h7 := seven_dvd ht
  exact order_candidates ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ h7 hd
    (seven_residue h7) (no_order_56 H)

theorem seven_even_orders (ht : IsPretransitive H Label) (ha : H ≤ A7) :
    Nat.card H ∈ [7,21,168,2520] := by
  by_cases hn : A7 ≤ H
  · rw [le_antisymm ha hn,A7,nat_card_alternatingGroup,Nat.card_fin]
    decide
  have he := seven_residue_even ha (seven_dvd ht)
  have hc := seven_orders ht hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
  rcases hc with h|h|h|h|h <;> rw [h] at he ⊢ <;> first | decide | exact absurd he (by decide)

theorem seven_even_counts (ht : IsPretransitive H Label) (ha : H ≤ A7) :
    Nat.card (Sylow 7 H) ∈ [1,8,120] ∧ Nat.card (Sylow 7 H) ∣ 120 := by
  have he := sylow_seven_product (seven_dvd ht)
  have hc := seven_even_orders ht ha
  have hh : Nat.card (Sylow 7 H) = 1 ∨ Nat.card (Sylow 7 H) = 8 ∨
      Nat.card (Sylow 7 H) = 120 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h|h|h|h <;> rw [h] at he
    · exact Or.inl (Nat.eq_of_mul_eq_mul_right (show 0 < 7 by decide) he)
    · exact Or.inl (Nat.eq_of_mul_eq_mul_right (show 0 < 21 by decide) he)
    · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_right (show 0 < 21 by decide) he))
    · exact Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_right (show 0 < 21 by decide) he))
  rcases hh with h|h|h <;> rw [h] <;> decide

end Septic.Price
