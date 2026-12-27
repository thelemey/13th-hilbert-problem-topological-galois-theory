import Septic.TripleBalance

/-! Записка 45, §§4–5. Сумма вкладов одноцветных троек.
В отмеченной точке остаются две возможные окраски отмеченной метки. -/
namespace Septic
open Finset

theorem subset_count (A : Finset Label) (n : ℕ) :
    #{T : LabelSet n | T.val ⊆ A} = A.card.choose n := by
  rw [← card_powersetCard]
  refine card_bij (fun T _ => T.val) ?_ ?_ ?_
  · intro T h
    exact mem_powersetCard.mpr ⟨(mem_filter.mp h).2,T.property⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro U hU
    obtain ⟨ha,hb⟩ := mem_powersetCard.mp hU
    exact ⟨⟨U,hb⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

def monoTriple (A : Finset Label) (T : LabelSet 3) : ℤ :=
  (if T.val ⊆ A then 1 else 0) + (if T.val ⊆ Aᶜ then 1 else 0)

def monoCount (a : ℕ) : ℤ :=
  (a.choose 3 : ℤ) + (7-a).choose 3

theorem mono_sum (A : Finset Label) : (∑ T, monoTriple A T) = monoCount A.card := by
  unfold monoTriple
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    subset_count,subset_count,card_compl]
  simp [monoCount,Label]

theorem ordinary_sum (A : Finset Label) (m : ℤ) :
    (∑ T, 2*m*monoTriple A T) = 2*m*monoCount A.card := by
  rw [← mul_sum,mono_sum]

theorem marked_sum {A : Finset Label} {i : Label} (hi : i ∉ A) (r s : ℤ) :
    (∑ T, (r*monoTriple (insert i A) T + s*monoTriple A T)) =
      r*monoCount (A.card+1) + s*monoCount A.card := by
  rw [sum_add_distrib,← mul_sum,← mul_sum,mono_sum,mono_sum,card_insert_of_notMem hi]

theorem mono_table : (fun i : Fin 8 => monoCount i) = ![35,20,10,5,5,10,20,35] := by
  funext i
  fin_cases i <;> decide

end Septic
